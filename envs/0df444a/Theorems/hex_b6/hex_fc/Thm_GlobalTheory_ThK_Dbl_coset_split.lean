-- Prove2me | Theorems.hex_b6.hex_fc.Thm_GlobalTheory_ThK_Dbl_coset_split
-- name    : GlobalTheory.ThK.Dbl.coset_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:41:43.164713+00:00
-- url     : https://prove2.me/theorems/b6fcd3e8-7383-50ce-970e-59b938f84822
-- title:
--   Dbl: coset split
-- statement:
--   The Dbl construction uses the coset split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L147-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L147-L159

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open GroundTheory.Automorphic.GJMatrix GroundTheory.Global

theorem GlobalTheory.ThK.Dbl.coset_split (J) (b : κ ⊕ κ → Af F) (a : κ → Af F) :
    (fun u => finiteTensor (fun i => cosetIndicator J (b i)) (Sum.elim (u + a) u)) =
      finiteTensor (fun i => cosetIndicator J (b (.inl i) - b (.inr i))) a •
        finiteTensor fun i => cosetIndicator J (b (.inr i)) := by sorry
