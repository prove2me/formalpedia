-- Prove2me | Theorems.hex_db.hex_5d.Thm_GlobalTheory_GKExtensionToSmoothVectors_gkExtension
-- name    : GlobalTheory.GKExtensionToSmoothVectors.gkExtension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:34:15.343514+00:00
-- url     : https://prove2.me/theorems/db5d5299-4e5f-51ca-9ecd-18461237977e
-- title:
--   GKExtension To Smooth Vectors: gk Extension
-- statement:
--   The GKExtension To Smooth Vectors construction uses the gk Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GkMapCuspFormsExtendsToSmoothVectors.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GkMapCuspFormsExtendsToSmoothVectors.lean#L15-L17

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_5e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GKModuleMapCuspFormsExtendsMultiplicitySpaceStatement
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GkMapCuspFormsExtendsToSmoothVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
  MeasureTheory NumberField Matrix
open GlobalTheory GlobalTheory.GKExtensionToSmoothVectors
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.GKExtensionToSmoothVectors.gkExtension :
    GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CasselmanWallach → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.GKExtension D := by sorry
