-- Prove2me | Theorems.hex_9a.hex_e0.Thm_GlobalTheory_CuspNF_CuspSub_isSmooth_finPart
-- name    : GlobalTheory.CuspNF.CuspSub.isSmooth_finPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:38:18.766004+00:00
-- url     : https://prove2.me/theorems/9ae01aa3-2527-523c-89c0-331f7f62ad05
-- title:
--   Cusp Sub: is Smooth fin Part
-- statement:
--   The Cusp Sub construction uses the is Smooth fin Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DifferentiableAtChart.lean#L473-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DifferentiableAtChart.lean#L473-L476

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DifferentiableAtChart
import Theorems.hex_41.hex_4f.Thm_GlobalTheory_CuspRep_CuspSub_isSmooth_finPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.LFun GlobalTheory.CuspRep
open scoped ContDiff Classical
open GlobalTheory GlobalTheory.CuspNF
variable (E : Type) [Field E] [NumberField E]
variable {E} {a : ℕ}
open GlobalTheory.CuspNF.CuspSub
variable (π π' : CuspSub E a)
variable {π π'}
variable (π)

theorem GlobalTheory.CuspNF.CuspSub.isSmooth_finPart : GlobalTheory.PRep.IsSmooth π.finPart := by sorry
