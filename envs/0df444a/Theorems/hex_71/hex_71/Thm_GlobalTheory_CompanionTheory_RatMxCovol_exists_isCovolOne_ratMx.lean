-- Prove2me | Theorems.hex_71.hex_71.Thm_GlobalTheory_CompanionTheory_RatMxCovol_exists_isCovolOne_ratMx
-- name    : GlobalTheory.CompanionTheory.RatMxCovol.exists_isCovolOne_ratMx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:25:09.402372+00:00
-- url     : https://prove2.me/theorems/71712c5b-c975-5519-902f-f240a2bad105
-- title:
--   Rat Mx Covol: exists is Covol One rat Mx
-- statement:
--   The Rat Mx Covol construction uses the exists is Covol One rat Mx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/ExistsIsCovolOneRatMx.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/ExistsIsCovolOneRatMx.lean#L12-L17

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_IsOrthogonalSlopeTestFamily
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLattice
import Definitions.hex_e6.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsIsCovolOneRatMx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv Formalism.IndefR.Mi Formalism.IndefR.Mult MeasureTheory Matrix GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData GlobalTheory.CompanionTheory.SepInhab
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatMxCovol

theorem GlobalTheory.CompanionTheory.RatMxCovol.exists_isCovolOne_ratMx : ∀ (D : D7) (m n : ℕ), ∃ (μ : Measure (Mx D m n)) (𝓕 : Set (Mx D m n)),
    IsCovolOne (ratMx D m n) μ 𝓕 := by sorry
