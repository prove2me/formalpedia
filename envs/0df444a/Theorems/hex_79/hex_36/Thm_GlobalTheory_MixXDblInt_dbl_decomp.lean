-- Prove2me | Theorems.hex_79.hex_36.Thm_GlobalTheory_MixXDblInt_dbl_decomp
-- name    : GlobalTheory.MixXDblInt.dbl_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:06:34.461562+00:00
-- url     : https://prove2.me/theorems/79362a99-37ab-5be6-96fd-11c0853b6f4f
-- title:
--   Mix XDbl Int: dbl decomp
-- statement:
--   The Mix XDbl Int construction uses the dbl decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlacesBoundTuple.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlacesBoundTuple.lean#L19-L29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_85.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneFactor
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_5b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDescendsAlongAdaptedPlaneStatement
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesBoundTuple
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixXDblInt

theorem GlobalTheory.MixXDblInt.dbl_decomp {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n n₁ d : ℕ} (H : Plane E n n₁)
    (a₁ a₂ : Fin d → AE F E) (z₁ z₂ : Matrix (Fin n₁) (Fin d) (AE F E)) : Matrix.fromCols z₁ᵀ z₂ᵀ * (dblEmb (F := F) H.ι)ᵀ +
      (Matrix.vecMulVec a₁ (Sum.elim (incV F H.x) 0) + Matrix.vecMulVec a₂ (Sum.elim 0 (incV F H.x))) =
      Matrix.fromCols (Matrix.vecMulVec (incV F H.x) a₁ + incM F H.ι * z₁)ᵀ
        (Matrix.vecMulVec (incV F H.x) a₂ + incM F H.ι * z₂)ᵀ := by sorry
