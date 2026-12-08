-- Prove2me | Theorems.hex_97.hex_88.Thm_FBConverseQC_lemma_30
-- name    : FBConverseQC.lemma_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:10.509079+00:00
-- url     : https://prove2.me/theorems/97886b3b-0131-58f0-b48b-944cfc8040fd
-- title:
--   Lemma 30: $I^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)\le(I(\mathcal E,\rho_A)+h(\epsilon))/(1-\epsilon)$
-- statement:
--   For every channel $\mathcal E$, state $\rho_A$ and $\epsilon\in[0,1)$,
--   $$(1-\epsilon)\,I^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)\le I(\mathcal E,\rho_A)+h(\epsilon),$$
--   with $I^{\mathbf{ALL}}_\epsilon=-\log\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)$ in the extended reals and $I(\mathcal E,\rho_A)=S(\rho_A)+S(\mathcal E\rho_A)-S(\mathcal E\rho_{\tilde AA})$ (128), all in bits; i.e. (135).
--
--   Differences from the source:
--   - encoding: I^ALL_ϵ(E, ρ_A) ≤ (I(E, ρ_A) + h(ϵ))/(1 − ϵ) → (1 − ϵ) · negLog2 (β^ALL_ϵ(E, ρ_A)) ≤ I(E, ρ_A) + h(ϵ) in EReal; reason: 1 − ϵ > 0; −log 0 = +∞ as in the paper, so no junk Real.logb 2 0
--   - encoding: log with no printed base → base 2 for I, h and −log β; reason: a common base; the inequality is base-invariant
--   - reading: ϵ (with division by 1 − ϵ) → ϵ ∈ [0,1); reason: the expression is defined only for ϵ < 1
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Lemma 30, p. 11

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Lemma 30, p. 11, Eq. (135):
`I^ALL_ϵ(E, ρ_A) ≤ (I(E, ρ_A) + h(ϵ))/(1 − ϵ)` for `ϵ ∈ [0,1)`, with `I^ALL_ϵ = −log β^ALL_ϵ(E, ρ_A)`
(`EReal`, `−log 0 = +∞`), written after multiplying by `1 − ϵ > 0`. -/
theorem lemma_30 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] (E : QMap a b) (hE : IsCPTP E)
    (ρ : Matrix a a ℂ) (hρ : IsState ρ) (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ < 1) :
    ((1 - ϵ : ℝ) : EReal) * negLog2 (betaChanALL ϵ E ρ) ≤
      ((chanMutualInfo E ρ + binEnt ϵ : ℝ) : EReal) := by sorry

end FBConverseQC
