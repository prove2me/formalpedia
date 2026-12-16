-- Prove2me | Theorems.hex_89.hex_d8.Thm_GlobalTheory_TorRef_StepCheck_formAt_id_of_isMonomial
-- name    : GlobalTheory.TorRef.StepCheck.formAt_id_of_isMonomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:31:33.452438+00:00
-- url     : https://prove2.me/theorems/89d856f1-c430-50f0-ac06-285293e6100b
-- title:
--   Step Check: form At id of is Monomial
-- statement:
--   The Step Check construction uses the form At id of is Monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L168-L172

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormAtIdOfIsMonomial
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.StepCheck
variable {R : Type} [CommRing R] [IsDomain R] {Dg : DegPre R}

theorem GlobalTheory.TorRef.StepCheck.formAt_id_of_isMonomial {ϖ : R} {be : LinearMap.BilinForm ℤ Dg.X} (h : IsMonomial Dg ![ϖ] ![be]) :
    FormAt Dg (RingHom.id R) ϖ be := by sorry
