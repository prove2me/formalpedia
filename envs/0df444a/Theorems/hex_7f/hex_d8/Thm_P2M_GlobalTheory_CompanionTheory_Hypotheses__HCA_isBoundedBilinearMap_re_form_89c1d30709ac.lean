-- Prove2me | Theorems.hex_7f.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_isBoundedBilinearMap_re_form_89c1d30709ac
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_isBoundedBilinearMap_re_form_89c1d30709ac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:03:56.937342+00:00
-- url     : https://prove2.me/theorems/7fd85124-4653-5420-927c-e97ab0f8dd16
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA is Bounded Bilinear Map re form 89c1d30709ac: P2 M Global Theory Companion Theory Hypotheses  HCA is Bounded Bilinear Map re form 89c1d30709ac
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA is Bounded Bilinear Map re form 89c1d30709ac construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA is Bounded Bilinear Map re form 89c1d30709ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorHermitianFormGrowth.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorHermitianFormGrowth.lean#L16-L36

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_ae.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorHermitianFormGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_isBoundedBilinearMap_re_form_89c1d30709ac {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : H → H → ℂ) (Mb : ℝ) (hadd : ∀ x y z, Q x (y + z) = Q x y + Q x z)
    (hsmul : ∀ (c : ℂ) x y, Q x (c • y) = c * Q x y) (hconj : ∀ x y, Q y x = star (Q x y))
    (hbd : ∀ x y, ‖Q x y‖ ≤ Mb * ‖x‖ * ‖y‖) :
    IsBoundedBilinearMap ℝ (fun p : H × H => (Q p.1 p.2).re) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«isBoundedBilinearMap_re_form» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_isBoundedBilinearMap_re_form_89c1d30709ac
