-- Prove2me | Theorems.hex_7b.hex_00.Thm_GlobalTheory_DefiniteDecomp_coe_tMap
-- name    : GlobalTheory.DefiniteDecomp.coe_tMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:32:40.137872+00:00
-- url     : https://prove2.me/theorems/7b005883-1fd9-5f46-94cf-7d826085f495
-- title:
--   Definite Decomp: coe t Map
-- statement:
--   The Definite Decomp construction uses the coe t Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteAndMass.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteAndMass.lean#L98-L103

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefClassDecompIff
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MassFormulaPositivity
import Definitions.hex_6a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAndMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteDecomp
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LevelSubgroupStabilizers GlobalTheory.Mass NumberField
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [inst : StarRing E] [Algebra F E]

theorem GlobalTheory.DefiniteDecomp.coe_tMap (W : HSpace E) : (tMap (Formalism.L2.Herm.crd W) W.L0 : Set (Fin W.rank → E)) = latCoord W := by sorry
