-- Prove2me | Theorems.hex_4d.hex_5a.Thm_GlobalTheory_ThK_Dbl_Dense_hf_cs_cs
-- name    : GlobalTheory.ThK.Dbl.Dense.hf_cs_cs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:39:36.764457+00:00
-- url     : https://prove2.me/theorems/4d5aa0a7-9e21-561b-8b37-4d7633d97c18
-- title:
--   Dense: hf cs cs
-- statement:
--   The Dense construction uses the hf cs cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/DenseM.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/DenseM.lean#L74-L89

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_fb.hex_89.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseM
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ComplexOrder Kronecker
variable {n d : ℕ}
variable {A θ : Matrix (Fin n) (Fin n) ℂ} {C θ' : Matrix (Fin d) (Fin d) ℂ}

theorem GlobalTheory.ThK.Dbl.Dense.hf_cs_cs (h : IsCartan A θ) (h' : IsCartan (Complex.I • C) θ') (x y) :
    hf A C (cs θ θ' x) (cs θ θ' y) = hf A C x y := by sorry
