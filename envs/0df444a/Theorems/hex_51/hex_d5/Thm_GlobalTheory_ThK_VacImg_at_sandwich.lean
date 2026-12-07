-- Prove2me | Theorems.hex_51.hex_d5.Thm_GlobalTheory_ThK_VacImg_at_sandwich
-- name    : GlobalTheory.ThK.VacImg.at_sandwich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:20:50.884725+00:00
-- url     : https://prove2.me/theorems/51d56b74-94bb-583d-a254-5bd8fb31cabd
-- title:
--   Vac Img: at sandwich
-- statement:
--   The Vac Img construction uses the at sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMapPiInfEmb.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMapPiInfEmb.lean#L27-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_f1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMapPiInfEmb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.ThK.EvAt0.PolD GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.VacImg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.VacImg.at_sandwich {n n₁ d d₁ : ℕ} (P : Matrix (Fin n) (Fin n₁) (AE F E)) (Q : Matrix (Fin d) (Fin d₁) (AE F E))
    (z : Matrix (Fin n₁) (Fin d₁) (AE F E)) (hz : At (evI F) z) : At (evI F) (P * z * Qᵀ) := by sorry
