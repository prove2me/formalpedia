-- Prove2me | Theorems.hex_4d.hex_df.Thm_SimpleOmega94_compression_outer
-- name    : SimpleOmega94.compression_outer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T14:48:41.657398+00:00
-- url     : https://prove2.me/theorems/4ddfb0f7-065d-503e-afa7-6e0cf357f9b4
-- title:
--   Field descent, seat-table batching, outer compression loop, and wide chunk routing (Section 7.4)
-- statement:
--   **Section 7.4 (Outer Compression Machinery, Field Descent, and Wide Chunk Routing):**
--
--   Over a prime field $k = \mathbb{F}_p$, we establish the three field-level and routing reductions underlying Theorem 7.1 (Network compression):
--
--   1. **Field descent ($k_1 \to \mathbb{F}_p$):** There is an absolute constant $C_{\mathrm{desc}} \ge 1$ such that for every finite field extension $k_1 / \mathbb{F}_p$ of degree $D_1 = [k_1 : \mathbb{F}_p]$ and every tensor $U : \{0, 1\}^n \to \mathbb{F}_p$,
--      \[
--        \operatorname{vol}_{\mathbb{F}_p}(U) \;\le\; C_{\mathrm{desc}}\,D_1^2 \bigl(\operatorname{vol}_{k_1}(\iota \circ U) + n + 1\bigr),
--      \]
--      where $\iota : \mathbb{F}_p \hookrightarrow k_1$ is the canonical embedding.
--
--   2. **Seat-table batching and outer compression loop (Proposition 7.6 $\Rightarrow$ Theorem 7.1):** Assuming wide routing (`Tag(h, w)`) over $\mathbb{F}_p$ and the one-arity-raising-step theorem (Proposition 7.6) over a fixed finite extension $k_1 / \mathbb{F}_p$ producing $O(\log h)$ universal seat tables $W_r$ of arity $u_r \le 2 h^{b + (1+\delta_0)a}$ with $W_r(0, \dots) = 1$, Theorem 7.1 holds over $\mathbb{F}_p$: for all $A \ge 1$ and $\xi, \varepsilon \in (0, 1)$, every sufficiently large $\ell$ and every $U : \{0, 1\}^\ell \to \mathbb{F}_p$ with $\operatorname{vol}_{\mathbb{F}_p}(U) \le \ell^A$ admits $1 \le j \le 2^{\ell^\xi}$ satisfying
--      \[
--        \operatorname{vol}_{\mathbb{F}_p}\bigl(U^{\otimes j}\bigr) \;\le\; j\,\ell^{1 + \varepsilon}.
--      \]
--
--   3. **Wide stable sorting and $1$-to-$1$ chunk-routing bijection:** Assuming wide routing over $\mathbb{F}_p$, for every $\zeta > 0$ there exist $a \ge 2$ and $C > 0$ such that over every field $K$ admitting a ring homomorphism $\mathbb{F}_p \to K$ and for all $h \ge 1$:
--      - $\operatorname{vol}_K(\mathrm{Sort}(h, \ell_{\mathrm{key}}, v)) \le C \cdot 2^h (\ell_{\mathrm{key}} + v)\, h^\zeta$ whenever $\ell_{\mathrm{key}} + v \ge h^a$;
--      - the $1$-to-$1$ bijection indicator on $2^h$ outgoing and $2^h$ incoming $w$-bit chunks has $\operatorname{vol}_K \le C \cdot 2^h w\, h^\zeta$ whenever $w \ge h^a$.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option autoImplicit false

open scoped Classical

namespace SimpleOmega94

/-- **Section 7.4 (Outer compression machinery, field descent, and wide chunk routing):**
Over a prime field `k = ZMod p`:
1. **Field descent (`k₁ → ZMod p`):** There is an absolute constant `C_desc ≥ 1` such that for any
   finite extension `k₁ / ZMod p` of degree `D₁ = [k₁ : ZMod p]` and any `ZMod p`-valued tensor
   `U : (Fin nExt → Bool) → ZMod p`, lifting `U` to `k₁` drops trivalent volume by at most
   `C_desc · D₁²`: `netVol (ZMod p) U ≤ C_desc · D₁² · (netVol k₁ (algebraMap (ZMod p) k₁ ∘ U) + nExt + 1)`.
2. **Universal seat-table batching + outer iteration (`Proposition 7.6 → Theorem 7.1`):**
   Assuming wide routing (`hWide`) over `ZMod p` and the one-arity-raising-step theorem
   (Proposition 7.6) over a fixed finite extension `k₁ / ZMod p`, Theorem 7.1 (Network compression)
   holds over `ZMod p`: for every `A ≥ 1` and `ξ, ε ∈ (0, 1)`, every large `ℓ` and every
   `U : (Fin ℓ → Bool) → ZMod p` with `netVol (ZMod p) U ≤ ℓ ^ A` admits `1 ≤ j ≤ 2^(ℓ^ξ)` with
   `netVol (ZMod p) (tensorPowFun j U) ≤ j · ℓ^(1 + ε)`.
3. **Wide stable sorting and 1-to-1 chunk-routing bijection:** Assuming wide routing (`hWide`)
   over `ZMod p`, for every `ζ > 0` there exist `a ≥ 2` and `C > 0` such that over every field `K`
   admitting a ring homomorphism `ZMod p →+* K` and for all `h ≥ 1`:
   - `sortFun K h lkey v` has volume `≤ C · 2^h · (lkey + v) · h^ζ` whenever `h^a ≤ lkey + v`;
   - the 1-to-1 chunk-routing bijection indicator on `2^h` outgoing and `2^h` incoming `w`-bit
     chunks has volume `≤ C · 2^h · w · h^ζ` whenever `h^a ≤ w`. -/
theorem compression_outer
    (p : ℕ) [Fact (Nat.Prime p)] :
    (∃ C_desc : ℕ, 1 ≤ C_desc ∧
      ∀ (k₁ : Type) [Field k₁] [Algebra (ZMod p) k₁] [FiniteDimensional (ZMod p) k₁]
        (nExt : ℕ) (U : (Fin nExt → Bool) → ZMod p),
        let D₁ : ℕ := Module.finrank (ZMod p) k₁
        netVol (ZMod p) U ≤
          C_desc * D₁ ^ 2 * (netVol k₁ (fun x => algebraMap (ZMod p) k₁ (U x)) + nExt + 1)) ∧
    ((∀ ζ : ℝ, 0 < ζ →
        ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
          ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
            (netVol (ZMod p) (tagFun (ZMod p) h w) : ℝ) ≤
              C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
      (∀ (δ₀ β : ℝ), 0 < δ₀ → δ₀ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
        ∃ (k₁ : Type) (_instF : Field k₁) (_instAlg : Algebra (ZMod p) k₁)
          (_instFD : FiniteDimensional (ZMod p) k₁) (a₀ : ℝ),
          0 < a₀ ∧
          ∀ (a : ℝ), 0 < a → a ≤ a₀ →
            ∃ (C_a : ℝ) (C_seat n₀ : ℕ), 0 < C_a ∧ 1 ≤ C_seat ∧ 2 ≤ n₀ ∧
              ∀ (n : ℕ), n₀ ≤ n →
                let h : ℕ := Nat.clog 2 n
                ∀ (b : ℝ), β ≤ b → b ≤ 1 / 2 →
                  ∀ (e m : ℕ), 1 ≤ e → n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 10) →
                    (e : ℝ) ≤ (m : ℝ) * (h : ℝ) ^ (-(2 * a)) →
                    ∀ (N : TensorNet k₁ e),
                      N.size ≤ m →
                      (∀ v : Fin N.numVerts, (N.deg v : ℝ) ≤ (h : ℝ) ^ b) →
                      (∃ (K_in : ℕ) (u_in : Fin K_in → ℕ)
                          (W_in : ∀ r : Fin K_in, (Fin (u_in r) → Bool) → k₁),
                        K_in ≤ C_seat * (Nat.log2 h + 1) ∧
                        (∀ r : Fin K_in,
                          ∃ hu : 1 ≤ u_in r,
                            (u_in r : ℝ) ≤ (h : ℝ) ^ b ∧
                            ∀ y : Fin (u_in r) → Bool,
                              y ⟨0, hu⟩ = false → W_in r y = 1) ∧
                        (∀ v : Fin N.numVerts,
                          N.deg v ≤ 3 ∨
                          ∃ (r : Fin K_in) (hdeg : N.deg v = u_in r),
                            ∀ y : Fin (N.deg v) → Bool,
                              N.table v y = W_in r (fun q => y (Fin.cast hdeg.symm q)))) →
                      ∃ (d : ℕ) (N' : TensorNet k₁ (d * e)),
                        1 ≤ d ∧
                        (d : ℝ) ≤ (2 : ℝ) ^ (C_a * ((Nat.log2 h + 1 : ℕ) : ℝ) ^ 2) ∧
                        N'.eval = tensorPowFun d N.eval ∧
                        (N'.size : ℝ) ≤ (m : ℝ) * (d : ℝ) * (h : ℝ) ^ (-(1 - δ₀) * a) ∧
                        ∃ (K_out : ℕ) (u_out : Fin K_out → ℕ)
                          (W_out : ∀ r : Fin K_out, (Fin (u_out r) → Bool) → k₁),
                          K_out ≤ C_seat * (Nat.log2 h + 1) ∧
                          (∀ r : Fin K_out,
                            ∃ hu : 1 ≤ u_out r,
                              (u_out r : ℝ) ≤ 2 * (h : ℝ) ^ (b + (1 + δ₀) * a) ∧
                              ∀ y : Fin (u_out r) → Bool,
                                y ⟨0, hu⟩ = false → W_out r y = 1) ∧
                          (∀ v : Fin N'.numVerts,
                            N'.deg v ≤ 3 ∨
                            ∃ (r : Fin K_out) (hdeg : N'.deg v = u_out r),
                              ∀ y : Fin (N'.deg v) → Bool,
                                N'.table v y = W_out r (fun q => y (Fin.cast hdeg.symm q)))) →
      ∀ (A : ℕ) (ξ ε : ℝ), 1 ≤ A → 0 < ξ → ξ < 1 → 0 < ε → ε < 1 →
        ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
          ∀ (ℓ : ℕ), ℓ₀ ≤ ℓ →
            ∀ (U : (Fin ℓ → Bool) → ZMod p),
              netVol (ZMod p) U ≤ ℓ ^ A →
              ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ ξ) ∧
                (netVol (ZMod p) (tensorPowFun j U) : ℝ) ≤ (j : ℝ) * (ℓ : ℝ) ^ (1 + ε)) ∧
    ((∀ ζ : ℝ, 0 < ζ →
        ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
          ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
            (netVol (ZMod p) (tagFun (ZMod p) h w) : ℝ) ≤
              C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
      ∀ ζ : ℝ, 0 < ζ →
        ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
          ∀ (K : Type) [Field K], (ZMod p →+* K) →
            ∀ (h : ℕ), 1 ≤ h →
              (∀ (lkey v : ℕ), h ^ a ≤ lkey + v →
                (netVol K (sortFun K h lkey v) : ℝ) ≤
                  C * (2 ^ h : ℝ) * ((lkey + v : ℕ) : ℝ) * (h : ℝ) ^ ζ) ∧
              (∀ (w : ℕ), h ^ a ≤ w →
                let bijFun : (Fin (2 ^ h * (2 * w)) → Bool) → K := fun input =>
                  let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
                    input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
                  let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
                    input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
                  if ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i) then 1 else 0
                (netVol K bijFun : ℝ) ≤
                  C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ)) := by
  sorry

end SimpleOmega94
