-- Prove2me | Theorems.hex_81.hex_57.Thm_AdvFTQC_AlphabetReduction_claim_7_5
-- name    : AdvFTQC.AlphabetReduction.claim_7_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T09:02:28.580925+00:00
-- url     : https://prove2.me/theorems/815763ee-63f4-56cb-aeed-158a9a74e2b1
-- title:
--   Claim 7.5 — linear and bilinear maps by $\{CX_*,CCX_*,\mathrm{Init}_*\}$ circuits of logarithmic time (corrected: space $\max\{8mn,m+n\}$, $\max\{16m_1m_2n,m_1+m_2+n\}$)
-- statement:
--   Let $q$ be a prime power.
--   1. For every linear map $A:\mathbb F_q^m\to\mathbb F_q^n$ there is a circuit over $q$-dimensional qudits with the following properties:
--      * it uses gate set $\{CX_*,\mathrm{Init}_*\}$;
--      * it uses space $\le\max\{8mn,\,m+n\}$ and time $\le4\log_2(nm)+32$;
--      * it applies the unitary $|x,x'\rangle\mapsto|x,x'+A(x)\rangle$.
--   2. For every bilinear map $B:\mathbb F_q^{m_1}\times\mathbb F_q^{m_2}\to\mathbb F_q^n$ there is a circuit with the following properties:
--      * it uses gate set $\{CX_*,CCX_*,\mathrm{Init}_*\}$;
--      * it uses space $\le\max\{16m_1m_2n,\,m_1+m_2+n\}$ and time $\le8\log_2(m_1m_2n)+64$;
--      * it applies the unitary $|x_1,x_2,x'\rangle\mapsto|x_1,x_2,x'+B(x_1,x_2)\rangle$.
--
--   "Applies the unitary $U$" means that the circuit's input and output qudits are the registers of $U$ and its channel $\mathcal Q[\zeta](\cdot)$ is $\rho\mapsto U\rho U^\dagger$. The circuit has no classical function gates, so its postselection coordinates are empty.
--
--   Differences from the source:
--   - correction: space ≤ 8mn and space ≤ 16 m₁ m₂ n → space ≤ max{8mn, m + n} and ≤ max{16 m₁ m₂ n, m₁ + m₂ + n}; reason: a circuit with input qudits [m] ⊔ [n] uses space ≥ m + n, which exceeds 8mn = 0 when m = 0 < n (or n = 0 < m); see DISPROOF.md. For m, n ≥ 1 (resp. m₁, m₂, n ≥ 1) the register size is ≤ 8mn (resp. 16 m₁ m₂ n), so the corrected bound equals the printed one; only the degenerate dimensions change
--   - encoding: log(nm), log(m₁ m₂ n) (base 2) → Real.logb 2 (n m), Real.logb 2 (m₁ m₂ n); at a zero argument Lean's value is 0; reason: the printed log is undefined at 0; there the registers' maps are trivial and the bound 32 (resp. 64) is the one Lean states
--   - encoding: the circuit applies the unitary U → Q.postRun ζ = ρ ↦ U ρ U† for every postselection ζ (Q has no CF gates, so ζ is trivial), with U = basisMapOp of the basis map; reason: a circuit 'applies' a unitary when its channel is conjugation by it (Definition 3.12)
--   - encoding: a quantum circuit using space |N| and time T → existential finite qudit type N, postselection coordinates M, time T : ℕ and Q : Circuit F N I O M T with IsWellFormed; space is Fintype.card N; reason: Lean convention for 'there is a circuit' (as in missions I-V)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 7.5, p. 86

import Mathlib
import Definitions.hex_d6.hex_29.Def_AdvFTQC_AlphabetReduction_FieldExt

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-- **Claim 7.5** (in the proof of Lemma 7.4; arXiv:2608.16857v2, p. 86). Let `F = F_q` be a finite
field.
1. For every linear map `A : F_q^m → F_q^n` there is a quantum circuit over `q`-dimensional qudits
   using gate set `{CX*, Init*}`, space `≤ max{8mn, m + n}` and time `≤ 4 log₂(nm) + 32` whose channel
   is `ρ ↦ U ρ U†` for the unitary `U|x, x'⟩ = |x, x' + A(x)⟩` on the qudits `[m] ⊔ [n]`.
2. For every bilinear map `B : F_q^{m₁} × F_q^{m₂} → F_q^n` there is a quantum circuit using gate set
   `{CX*, CCX*, Init*}`, space `≤ max{16 m₁ m₂ n, m₁ + m₂ + n}` and time `≤ 8 log₂(m₁ m₂ n) + 64` whose
   channel is `ρ ↦ U ρ U†` for `U|x₁, x₂, x'⟩ = |x₁, x₂, x' + B(x₁, x₂)⟩` on `[m₁] ⊔ [m₂] ⊔ [n]`.

The circuit's input and output qudits are the registers of `U`; its channel is `Q[ζ](·)` (the
circuit has no classical function gates, so its postselection coordinates are empty). The space
bounds `8mn`, `16 m₁ m₂ n` of the source are corrected by `max{·, number of register qudits}` (they
fail when a dimension is `0`; see `DISPROOF.md`); for `m, n ≥ 1` the two agree. -/
theorem claim_7_5 {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    (∀ (m n : ℕ) (A : (Fin m → F) →ₗ[F] (Fin n → F)),
      ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (M : Type) (T : ℕ)
        (Q : Circuit F N (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) M T),
        Q.IsWellFormed ∧ Q.UsesGateSet IsCXInit ∧
        Fintype.card N ≤ max (8 * m * n) (m + n) ∧
        (T : ℝ) ≤ 4 * Real.logb 2 (n * m) + 32 ∧
        ∀ ζ : M → ℂ, Q.postRun ζ =
          AdvFTQC.Gadgets.sandwich (basisMapOp (addLinMap A)) (basisMapOp (addLinMap A))ᴴ) ∧
    (∀ (m₁ m₂ n : ℕ) (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F)),
      ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (M : Type) (T : ℕ)
        (Q : Circuit F N (Fin m₁ ⊕ Fin m₂ ⊕ Fin n) (Fin m₁ ⊕ Fin m₂ ⊕ Fin n) M T),
        Q.IsWellFormed ∧ Q.UsesGateSet IsCXCCXInit ∧
        Fintype.card N ≤ max (16 * m₁ * m₂ * n) (m₁ + m₂ + n) ∧
        (T : ℝ) ≤ 8 * Real.logb 2 (m₁ * m₂ * n) + 64 ∧
        ∀ ζ : M → ℂ, Q.postRun ζ =
          AdvFTQC.Gadgets.sandwich (basisMapOp (addBilinMap B)) (basisMapOp (addBilinMap B))ᴴ) := by sorry

end AdvFTQC.AlphabetReduction
