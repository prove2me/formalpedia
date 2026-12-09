-- Prove2me | Theorems.hex_7b.hex_53.Thm_DupuisDecoupling_Coding_theorem_3_14
-- name    : DupuisDecoupling.Coding.theorem_3_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:21.26992+00:00
-- url     : https://prove2.me/theorems/7b53c083-2f0e-5a05-8520-adc07476ccd2
-- title:
--   Theorem 3.14 (one-shot coding with receiver side information): encoder $V$, decoder $\mathcal D$ with errors $2\sqrt{\delta_1}+\delta_2$ and $2\sqrt{2\sqrt{\delta_1}+\delta_2}$
-- statement:
--   Let $\psi^{ABR}$ be a pure state, $\mathcal N^{A'\to C}$ a completely positive trace-preserving superoperator with Stinespring dilation $U_{\mathcal N}^{A'\to CE}$ and complementary channel $\bar{\mathcal N}^{A'\to E}$, $\omega^{A''CE}=U_{\mathcal N}\cdot\sigma^{A''A'}$ with $\sigma$ any pure state and $A''\cong A'$, and $\varepsilon>0$. Then there exist an encoding partial isometry $V^{A\to A'}$ and a decoding superoperator $\mathcal D^{CB\to AB}$ such that
--   $$\big\|\bar{\mathcal N}(V\cdot\psi^{AR})-\omega^E\otimes\psi^R\big\|_1\le2\sqrt{\delta_1}+\delta_2$$
--   and
--   $$\big\|(\mathcal D\circ\mathcal N)(V\cdot\psi^{ABR})-\psi^{ABR}\big\|_1\le2\sqrt{2\sqrt{\delta_1}+\delta_2},$$
--   where
--   $$\delta_1=3\times2^{\frac12H^\varepsilon_{\max}(A)_\psi-\frac12H^\varepsilon_2(A'')_\omega}+24\varepsilon,\qquad\delta_2=3\times2^{-\frac12H^\varepsilon_2(A''|E)_\omega-\frac12H^\varepsilon_2(A|R)_\psi}+24\varepsilon.$$
--   Maps act with the identity on the remaining systems; logarithms base 2; unhalved trace norm. Both conclusions are stated.
--
--   Differences from the source:
--   - encoding: a CPTP superoperator N^{A′→C} with Stinespring dilation U_N^{A′→CE} and complementary channel N̄ → an isometry U : A′ → C ⊗ E (Matrix (c × e) a', U†U = 1) with N(X) = Tr_E[U·X] (stineOut U) and N̄(X) = Tr_C[U·X] (stineEnv U); reason: every CPTP map has a Stinespring dilation and, for a trace-preserving map, the dilating partial isometry of p. 10 is an isometry; quantifying over U covers every N with every dilation
--   - encoding: pure states ψ^{ABR}, σ^{A″A′} with A″ ≅ A′ → unit vectors ψ on a × (b × r) and s on a'' × a', with Fintype.card a'' = Fintype.card a'; reason: a pure state is the projector onto a unit vector; isomorphic systems are systems of equal dimension
--   - encoding: a decoding superoperator D^{CB→AB} → a map D with IsCP D (finite Kraus form, not necessarily trace preserving); reason: superoperators are the completely positive maps (p. 7), which by Choi-Kraus are exactly the finite Kraus sums
--   - encoding: smooth entropies H^ε = max/min over 𝔅(ρ, ε), with ±∞ possible at the boundary, and 2^{x} → EReal-valued sSup/sInf of the EReal entropies; 2^x via twoPow : EReal → [0, ∞] (2^{−∞} = 0, 2^{+∞} = ∞); δ's in [0, ∞] and √δ = δ^{1/2} in [0, ∞]; reason: same values whenever the max/min is attained; EReal/ENNReal avoid junk values at H = ±∞ and never meet ∞ − ∞ (H^ε_max < +∞ and H^ε_2 > −∞ for ε > 0)
--   - encoding: unconditional H^ε_max(A), H^ε_2(A″) → the conditional quantities given a trivial system (toUnit, conditioning on Unit); reason: the thesis's convention: unconditional entropies condition on a trivial system (p. 19); the ball around ρ^A and around ρ^A ⊗ 1 correspond
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 3.14, p. 48

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Theorem 3.14, p. 48 (PDF 60).

"Theorem 3.14. Let ψ^{ABR} be a pure state, N^{A′→C} be any completely positive trace-preserving
superoperator with Stinespring dilation U_N^{A′→CE} and complementary channel N̄^{A′→E}, let
ω^{A″CE} = U_N · σ^{A″A′}, where σ is any pure state and A″ ≅ A′, and let ε > 0. Then, there
exists an encoding partial isometry V^{A→A′} and a decoding superoperator D^{CB→AB} such that
‖N̄(V · ψ^{AR}) − ω^E ⊗ ψ^R‖₁ ⩽ 2√δ1 + δ2 and ‖(D ∘ N)(V · ψ^{ABR}) − ψ^{ABR}‖₁ ⩽ 2√(2√δ1 + δ2)
where δ1 = 3 × 2^{½H^ε_max(A)_ψ − ½H^ε_2(A″)_ω} + 24ε and
δ2 = 3 × 2^{−½H^ε_2(A″|E)_ω − ½H^ε_2(A|R)_ψ} + 24ε."

Encoding.
* `ψ^{ABR} = |ψ⟩⟨ψ|` for a unit vector `ψ` on `A ⊗ B ⊗ R` (indexed by `a × (b × r)`); `ψ^{AR}`,
  `ψ^A`, `ψ^R` are its marginals.
* A CPTP `N` together with a Stinespring dilation is given by the dilation itself: an isometry
  `U : A′ → C ⊗ E` (for trace-preserving `N` the partial isometry of p. 10 is an isometry), with
  `N(X) = Tr_E[U · X]` (`stineOut U`) and `N̄(X) = Tr_C[U · X]` (`stineEnv U`). Every CPTP map has
  such a dilation, so quantifying over `U` covers every `N` with every dilation.
* `σ^{A″A′} = |s⟩⟨s|` for a unit vector `s`, `|A″| = |A′|`; `ω^{A″CE} = (𝕀^{A″} ⊗ U) · σ`.
* Maps act with the identity on the other systems (`onFirst`, p. 7). `D^{CB→AB}` is a
  superoperator, i.e. completely positive (`IsCP`, Kraus form), not necessarily trace preserving.
* Unconditional `H^ε_max(A)_ψ`, `H^ε_2(A″)_ω` condition on a trivial system (`toUnit`). The
  exponents and `δ1, δ2` live in `[0, ∞]` (`twoPow`, `EReal` entropies), so `H = ±∞` is handled
  without junk values; `√δ` is `δ ^ (1/2)` in `[0, ∞]`; the trace norms are unhalved.
-/

open Matrix
open scoped Kronecker ENNReal

namespace DupuisDecoupling.Coding

/-- **Theorem 3.14 (one-shot quantum coding with side information at the receiver).** For a pure
`ψ^{ABR}`, a Stinespring isometry `U : A′ → CE` of the channel `N` (complement `N̄`), a pure
`σ^{A″A′}` with `|A″| = |A′|`, `ω^{A″CE} = U · σ` and `ε > 0`, there are a partial isometry
`V : A → A′` and a superoperator `D : CB → AB` with
`‖N̄(V · ψ^{AR}) − ω^E ⊗ ψ^R‖₁ ⩽ 2√δ1 + δ2` and `‖(D ∘ N)(V · ψ^{ABR}) − ψ^{ABR}‖₁ ⩽ 2√(2√δ1 + δ2)`,
`δ1 = 3·2^{½H^ε_max(A)_ψ − ½H^ε_2(A″)_ω} + 24ε`, `δ2 = 3·2^{−½H^ε_2(A″|E)_ω − ½H^ε_2(A|R)_ψ} + 24ε`. -/
theorem theorem_3_14 {a b r a' a'' c e : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    [Fintype a'] [DecidableEq a'] [Fintype a''] [DecidableEq a''] [Fintype c] [DecidableEq c]
    [Fintype e] [DecidableEq e]
    (ψ : a × b × r → ℂ) (hψ : IsUnitVec ψ)
    (U : Matrix (c × e) a' ℂ) (hU : IsIsometry U)
    (s : a'' × a' → ℂ) (hs : IsUnitVec s) (hdim : Fintype.card a'' = Fintype.card a')
    (ε : ℝ) (hε : 0 < ε) :
    let ψABR : Matrix (a × b × r) (a × b × r) ℂ := ketbra ψ
    let ψAR : Matrix (a × r) (a × r) ℂ := trMiddle ψABR
    let ψA : Matrix a a ℂ := WildeQIT.partialTraceRight ψAR
    let ψR : Matrix r r ℂ := WildeQIT.partialTraceLeft ψAR
    let ω : Matrix (a'' × (c × e)) (a'' × (c × e)) ℂ := onSecond (conjBy U) (ketbra s)
    let ωA'' : Matrix a'' a'' ℂ := WildeQIT.partialTraceRight ω
    let ωA''E : Matrix (a'' × e) (a'' × e) ℂ :=
      Matrix.of fun p q => ∑ k : c, ω (p.1, (k, p.2)) (q.1, (k, q.2))
    let ωE : Matrix e e ℂ := WildeQIT.partialTraceLeft ωA''E
    let δ1 : ℝ≥0∞ := 3 * twoPow (((1 / 2 : ℝ) : EReal) * smoothHMax ε (toUnit ψA) -
      ((1 / 2 : ℝ) : EReal) * smoothHTwo ε (toUnit ωA'')) + ENNReal.ofReal (24 * ε)
    let δ2 : ℝ≥0∞ := 3 * twoPow (-(((1 / 2 : ℝ) : EReal) * smoothHTwo ε ωA''E) -
      ((1 / 2 : ℝ) : EReal) * smoothHTwo ε ψAR) + ENNReal.ofReal (24 * ε)
    ∃ (V : Matrix a' a ℂ) (D : Matrix (c × b) (c × b) ℂ → Matrix (a × b) (a × b) ℂ),
      DupuisDecoupling.Decoupling.IsPartialIsometry V ∧ IsCP D ∧
      ENNReal.ofReal (WildeQIT.traceNorm
          (onFirst (stineEnv U) (onFirst (conjBy V) ψAR) - ωE ⊗ₖ ψR)) ≤
        2 * δ1 ^ (1 / 2 : ℝ) + δ2 ∧
      ENNReal.ofReal (WildeQIT.traceNorm
          ((onFirst D ((onFirst (stineOut U) (onFirst (conjBy V) ψABR)).submatrix
              (Equiv.prodAssoc c b r) (Equiv.prodAssoc c b r))).submatrix
            (Equiv.prodAssoc a b r).symm (Equiv.prodAssoc a b r).symm - ψABR)) ≤
        2 * (2 * δ1 ^ (1 / 2 : ℝ) + δ2) ^ (1 / 2 : ℝ) := by sorry

end DupuisDecoupling.Coding
