-- Prove2me | Theorems.hex_6c.hex_ba.Thm_GlobalTheory_Mem_EasyInputs_easy_inputs
-- name    : GlobalTheory.Mem.EasyInputs.easy_inputs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:58:47.508207+00:00
-- url     : https://prove2.me/theorems/6cbac42c-a8b1-5bdc-a58b-36099af60291
-- title:
--   Easy Inputs: easy inputs
-- statement:
--   The Easy Inputs construction uses the easy inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EasyInputs.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EasyInputs.lean#L77-L78

import Mathlib
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimKKapAtWcPos
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCharFamIsVacVec
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_0a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EasyInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.EasyInputs

theorem GlobalTheory.Mem.EasyInputs.easy_inputs : ∀ D : D7, CartanOK D ∧ SelfDualOK D ∧ SpOK D ∧ DimOK D ∧ PetAll D ∧ SmAll D := by sorry
