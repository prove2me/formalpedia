-- Prove2me | Theorems.hex_99.hex_05.Thm_GlobalTheory_TorCls_AtP_glMap_bijective
-- name    : GlobalTheory.TorCls.AtP.glMap_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:25:22.971313+00:00
-- url     : https://prove2.me/theorems/9905726f-3bc3-55af-b43c-98eadc4fb594
-- title:
--   At P: gl Map bijective
-- statement:
--   The At P construction uses the gl Map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L35-L45

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TorCls.AtP.glMap_bijective {R S : Type*} [CommRing R] [CommRing S] (n : ℕ) (f : R →+* S) (hf : Function.Bijective f) :
    Function.Bijective (GeneralLinearGroup.map (n := Fin n) f) := by sorry
