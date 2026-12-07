-- Prove2me | Theorems.hex_c0.hex_9f.Thm_GlobalTheory_T_gkMapCuspForms_extends_to_smoothVectors
-- name    : GlobalTheory.T.gkMapCuspForms_extends_to_smoothVectors
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:36:03.692654+00:00
-- url     : https://prove2.me/theorems/c09f3996-5926-504a-bc92-99ee0b0b455e
-- title:
--   T: gk Map Cusp Forms extends to smooth Vectors
-- statement:
--   The T construction uses the gk Map Cusp Forms extends to smooth Vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GkMapCuspFormsExtendsToSmoothVectorsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GkMapCuspFormsExtendsToSmoothVectorsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GkMapCuspFormsExtendsToSmoothVectors
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GkMapCuspFormsExtendsToSmoothVectorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gkMapCuspForms_extends_to_smoothVectors : GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CasselmanWallach → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.GKExtension D := by sorry
