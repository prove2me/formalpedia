-- Prove2me | Theorems.hex_89.hex_2d.Thm_GlobalTheory_Principalise_Model_step_origin
-- name    : GlobalTheory.Principalise.Model.step_origin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:34.32266+00:00
-- url     : https://prove2.me/theorems/892d1c3c-92c0-59cb-b267-e0df4c60a949
-- title:
--   Model: step origin
-- statement:
--   The Model construction uses the step origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsEmptyOfEffCartierBot.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsEmptyOfEffCartierBot.lean#L159-L162

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_50.hex_aa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsEmptyOfEffCartierBot_aede151d28a98fb7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Principalise GlobalTheory.Principalise.Model
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type) [Field k]

theorem GlobalTheory.Principalise.Model.step_origin : Smooth ((origin k).ker.subschemeι ≫ spMap (Polynomial.C : k →+* Polynomial k)) ∧
    ((origin k).ker.support : Set (Sp (Polynomial k))).Nonempty ∧ FinalTheorems.Blowup (𝟙 _) (origin k).ker := by sorry
