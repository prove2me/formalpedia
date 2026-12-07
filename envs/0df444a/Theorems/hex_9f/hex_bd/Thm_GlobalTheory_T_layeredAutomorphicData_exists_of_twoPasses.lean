-- Prove2me | Theorems.hex_9f.hex_bd.Thm_GlobalTheory_T_layeredAutomorphicData_exists_of_twoPasses
-- name    : GlobalTheory.T.layeredAutomorphicData_exists_of_twoPasses
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:08:55.925928+00:00
-- url     : https://prove2.me/theorems/9fbd7f44-8e38-562d-a2ed-5c7a3e67c2b4
-- title:
--   T: layered Automorphic Data exists of two Passes
-- statement:
--   The T construction uses the layered Automorphic Data exists of two Passes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LayeredAutomorphicDataExistsOfTwoPassesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LayeredAutomorphicDataExistsOfTwoPassesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_39.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LayeredAutomorphicDataExistsOfTwoPasses
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_71.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LayeredAutomorphicDataExistsOfTwoPassesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.layeredAutomorphicData_exists_of_twoPasses : (∀ D : D7, Formalism.L2.Theta.VolTieG D → StandardLattice.VolumeEqMass₂ D) → ∀ (KP : GroupRetwisting.BaseP) (Q Q' : V4.Slot), GroupRetwisting.BaseCond KP → GroupRetwisting.FirstG KP Q → GroupRetwisting.ExportF KP Q → GroupRetwisting.SecondG KP Q Q' → RecAtG (fun K D Y => GroupRetwisting.FromCoreAt Q' K D Y ∧ DQ.TupUsedAt D ∧ DQ.TwAllAt D Y.nch Y.xd ∧ DQ.MtStableAt D) := by sorry
