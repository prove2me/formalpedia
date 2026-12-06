-- Prove2me | Theorems.hex_63.hex_93.Thm_GlobalTheory_LeviModulus_HCoord_hmat_mulVec
-- name    : GlobalTheory.LeviModulus.HCoord.hmat_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:51.193727+00:00
-- url     : https://prove2.me/theorems/6393ff66-d2d0-533f-952c-0e35c967525e
-- title:
--   HCoord: hmat mul Vec
-- statement:
--   The HCoord construction uses the hmat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L73-L79

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_73.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMulVecIncV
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.LeviModulus.HCoord.hmat_mulVec (x u : Fin n → AE F E) (c : AE F E) (v : Fin n → AE F E) :
    hmat σ J x u c *ᵥ v = v + hA σ J v x • (u + c • x) - hA σ J v u • x := by sorry
