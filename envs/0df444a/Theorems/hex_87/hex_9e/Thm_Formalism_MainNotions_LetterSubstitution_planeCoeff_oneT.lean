-- Prove2me | Theorems.hex_87.hex_9e.Thm_Formalism_MainNotions_LetterSubstitution_planeCoeff_oneT
-- name    : Formalism.MainNotions.LetterSubstitution.planeCoeff_oneT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T04:50:51.127097+00:00
-- url     : https://prove2.me/theorems/879e7d43-59ea-53c2-972b-c84d8b8fe8e0
-- title:
--   Letter Substitution: plane Coeff one T
-- statement:
--   The Letter Substitution construction uses the plane Coeff one T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L58-L67

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_fd.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_MaxTwistDegreePderivLeAddOne
import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]

theorem Formalism.MainNotions.LetterSubstitution.planeCoeff_oneT (A : Module.End Kf (MvPolynomial τ Kf)) (F : MvPolynomial σ (MvPolynomial τ Kf))
    (nu : τ →₀ ℕ) :
    planeCoeff nu (oneT A F) = ∑ nu' ∈ nuSet F, (A (monomial nu' 1)).coeff nu • planeCoeff nu' F := by sorry
