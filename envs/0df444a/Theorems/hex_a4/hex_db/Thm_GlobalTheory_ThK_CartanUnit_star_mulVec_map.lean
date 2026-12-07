-- Prove2me | Theorems.hex_a4.hex_db.Thm_GlobalTheory_ThK_CartanUnit_star_mulVec_map
-- name    : GlobalTheory.ThK.CartanUnit.star_mulVec_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:10.579035+00:00
-- url     : https://prove2.me/theorems/a4db23ca-517e-523c-9849-cf7862f1fada
-- title:
--   Cartan Unit: star mul Vec map
-- statement:
--   The Cartan Unit construction uses the star mul Vec map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEigenvectorIdeleAbsolute.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEigenvectorIdeleAbsolute.lean#L17-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_60.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEigenvectorIdeleAbsolute
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CartanUnit
variable {n : ℕ}

theorem GlobalTheory.ThK.CartanUnit.star_mulVec_map (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : star (A *ᵥ x) = A.map star *ᵥ star x := by sorry
