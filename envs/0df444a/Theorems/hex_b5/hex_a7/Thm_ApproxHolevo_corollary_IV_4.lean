-- Prove2me | Theorems.hex_b5.hex_a7.Thm_ApproxHolevo_corollary_IV_4
-- name    : ApproxHolevo.corollary_IV_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:14.454799+00:00
-- url     : https://prove2.me/theorems/b5a77957-fa3a-51bf-9799-c8eea9b9ac30
-- title:
--   Corollary IV.4: $\mathrm{cov}_{\mathbf P}(\mathcal N_p)=p^2/2$ for $\mathcal N_p=p\mathcal A_p+(1-p)\mathcal D_p$
-- statement:
--   For $p\in[0,1]$ and the channel $\mathcal N_p=p\mathcal A_p+(1-p)\mathcal D_p$ of (32), the covariance parameter with respect to the Pauli group is $\mathrm{cov}_{\mathbf P}(\mathcal N_p)=\frac12\|\mathcal N_p-(\mathcal N_p)_{\mathbf P}\|_\diamond=\frac{p^2}2$.
--
--   Differences from the source:
--   - reading: the channel N_p of (32) (no range in the corollary) → p ∈ [0, 1]; reason: (32) defines N_p for p ∈ [0, 1]
--   - reading: cov_P(N_p), the smallest ε ≥ 0 with ½‖N_p − (N_p)_P‖⋄ ≤ ε → ½‖N_p − (N_p)_P‖⋄; reason: the smallest such ε is the distance itself
--   - encoding: the "projective" Pauli group P → the twirl (1/4) Σ_{σ ∈ {1,X,Y,Z}} σ† N_p(σ · σ†) σ; reason: footnote 1: phases drop out under conjugation
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Corollary IV.4, p. 14

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance
import Definitions.hex_5f.hex_a5.Def_ApproxHolevo_QubitChannels

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Corollary IV.4**, arXiv:1709.01111v3, p. 14. For `p ∈ [0, 1]` and
`N_p = p A_p + (1 − p) D_p` (Eq. (32)), the covariance parameter with respect to the Pauli
group is `cov_P(N_p) = p²/2`. -/
theorem corollary_IV_4 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    covParam (chanNp p) (twirlP (chanNp p)) = p ^ 2 / 2 := by sorry

end ApproxHolevo
