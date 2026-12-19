-- Prove2me | Theorems.hex_4b.hex_b2.Thm_UpperTheory_Mem_GeoExt_exists_reference_characters_over_extension
-- name    : UpperTheory.Mem.GeoExt.exists_reference_characters_over_extension
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:45:33.979052+00:00
-- url     : https://prove2.me/theorems/4bb2af9d-9e4a-5e8a-b758-df702cbaa790
-- title:
--   Geo Ext: exists reference characters over extension
-- statement:
--   The Geo Ext construction uses the exists reference characters over extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SemilinearForms/GeoExtFW.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SemilinearForms/GeoExtFW.lean#L131-L136

import Mathlib
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftCharactersAgreeOverEnlargedBase
import Definitions.hex_ba.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsJEnl
import Definitions.hex_4a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChiROfEnlarged
import Definitions.hex_f9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoreBaseFramesEqModelFramesEnlargedCoefficientBa
import Definitions.hex_01.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseReadingZeroWithoutEvaluationProperty
import Definitions.hex_69.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KapMoved
import Definitions.hex_28.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KsFormBaseChangeCrd
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapEqOtoLLEOOfPin
import Definitions.hex_79.hex_b8.Def_Development_AutomorphicArithmetic_UnitTensorPairings_ExtVecPairingIndepOfBaseSamePre
import Definitions.hex_49.hex_a1.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspEvalPropertyIndepOfBaseSamePre
import Definitions.hex_d7.hex_3d.Def_Development_AutomorphicArithmetic_UnitTensorPairings_LocalCuspNormsIndepOfBaseSamePre
import Definitions.hex_01.hex_46.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspCoreDatumTransportOfSamePre
import Definitions.hex_dc.hex_73.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspFormCoordsIdentificationOfSamePre
import Definitions.hex_78.hex_ac.Def_Development_AutomorphicArithmetic_UnitTensorPairings_PointEquivFamilyTransportOfSamePre
import Definitions.hex_e1.hex_83.Def_Development_AutomorphicArithmetic_SemilinearForms_GeoExtFW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Mult GlobalTheory.RealGeo
set_option maxHeartbeats 4000000
open UpperTheory UpperTheory.Mem UpperTheory.Mem.GeoExt

theorem UpperTheory.Mem.GeoExt.exists_reference_characters_over_extension {B B' : Base} {C : Cols B} {C' : Cols B'} {a : Late B C} {a' : Late B' C'} (hP : B'.toPre = B.toPre)
    (m : ℕ → ((AE a.D)ˣ →* Circle)) : ∃ m' : ℕ → ((AE a'.D)ˣ →* Circle), HEq m' m ∧ ∀ j, HEq (m' j) (m j) := by sorry
