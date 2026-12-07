-- Prove2me | Theorems.hex_73.hex_25.Thm_GlobalTheory_ThK_SqIntHerm_isHermND_smul_map
-- name    : GlobalTheory.ThK.SqIntHerm.isHermND_smul_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:32:49.879288+00:00
-- url     : https://prove2.me/theorems/7325032a-e938-5ffc-a7d7-cd9b102f13f5
-- title:
--   Sq Int Herm: is Herm ND smul map
-- statement:
--   The Sq Int Herm construction uses the is Herm ND smul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermNDSmulSkewForm.lean#L28-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHermNDSmulSkewForm.lean#L28-L44

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SqIntHerm
open Matrix

theorem GlobalTheory.ThK.SqIntHerm.isHermND_smul_map (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n : ℕ) (W : Spc F E n) (r s : ℕ) (hW : W.IsSkew σ B r s) (c : E) (hc : c ≠ 0) (hσc : σ c = -c) :
    IsHermND σ (c • W.J.map σ) := by sorry
