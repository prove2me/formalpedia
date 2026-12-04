-- Prove2me | Theorems.hex_78.hex_d7.Thm_P2M_GlobalTheory_Mem_Col2_ColIn_glob____5df9e6225bf9
-- name    : P2M_GlobalTheory_Mem_Col2_ColIn_glob____5df9e6225bf9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:19.909571+00:00
-- url     : https://prove2.me/theorems/78d78612-f153-5d36-9d88-441823b2db07
-- title:
--   P2 M Global Theory Mem Col2 Col In glob    5df9e6225bf9: P2 M Global Theory Mem Col2 Col In glob    5df9e6225bf9
-- statement:
--   The P2 M Global Theory Mem Col2 Col In glob    5df9e6225bf9 construction uses the P2 M Global Theory Mem Col2 Col In glob    5df9e6225bf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L249-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L249-L249

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
attribute [instance] ColIn.finι
open GlobalTheory.Mem.Col2.ColIn
variable {B : Base} {X : PreX B.toPre} (I : ColIn B X)

theorem P2M_GlobalTheory_Mem_Col2_ColIn_glob____5df9e6225bf9 : I.glob.σ₀ = B.embLL := by sorry

alias «GlobalTheory».«Mem».«Col2».«ColIn».«glob_σ₀» := P2M_GlobalTheory_Mem_Col2_ColIn_glob____5df9e6225bf9
