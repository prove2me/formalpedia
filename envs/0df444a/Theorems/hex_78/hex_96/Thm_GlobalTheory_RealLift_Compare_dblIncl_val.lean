-- Prove2me | Theorems.hex_78.hex_96.Thm_GlobalTheory_RealLift_Compare_dblIncl_val
-- name    : GlobalTheory.RealLift.Compare.dblIncl_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:07:34.488835+00:00
-- url     : https://prove2.me/theorems/7896e7db-abfd-59df-91bd-3df334847e5c
-- title:
--   Compare: dbl Incl val
-- statement:
--   The Compare construction uses the dbl Incl val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousDblIncl.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousDblIncl.lean#L33-L35

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousDblIncl
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.Compare
variable {R : Type} [CommRing R] {E : Type} [CommRing E] [Algebra R E] (c : E →ₐ[R] E) {β : Type} [Fintype β] [DecidableEq β]

theorem GlobalTheory.RealLift.Compare.dblIncl_val (JB : Matrix β β E) (g : UG c JB) :
    (((dblIncl c JB g : UG c (dbl JB)) : GL (β ⊕ β) E) : Matrix (β ⊕ β) (β ⊕ β) E) =
      Matrix.fromBlocks ((g : GL β E) : Matrix β β E) 0 0 1 := by sorry
