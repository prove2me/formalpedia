-- Prove2me | Theorems.hex_8a.hex_02.Thm_GlobalTheory_WeilSmallAct_infOne_smul_sub_one
-- name    : GlobalTheory.WeilSmallAct.infOne_smul_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:55:22.71249+00:00
-- url     : https://prove2.me/theorems/8a026c74-32ee-5762-9570-dabbaf7fd8f7
-- title:
--   Weil Small Act: inf One smul sub one
-- statement:
--   The Weil Small Act construction uses the inf One smul sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallUnitaryPreservesSchwartzSupport.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallUnitaryPreservesSchwartzSupport.lean#L49-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
noncomputable section
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.WeilSmallAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.WeilSmallAct.infOne_smul_sub_one {d : ℕ} (A : Matrix (Fin d) (Fin d) (AE F E))
    (h : A.map (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)) = 1) : infOne F • (A - 1) = 0 := by sorry
