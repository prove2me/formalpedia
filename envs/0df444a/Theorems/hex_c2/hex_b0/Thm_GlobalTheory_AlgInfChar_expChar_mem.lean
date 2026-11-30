-- Prove2me | Theorems.hex_c2.hex_b0.Thm_GlobalTheory_AlgInfChar_expChar_mem
-- name    : GlobalTheory.AlgInfChar.expChar_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:18:46.136887+00:00
-- url     : https://prove2.me/theorems/c2b014e7-b9c1-4b0e-8e0e-6f672fad476d
-- title:
--   Alg Inf Char: exp Char mem
-- statement:
--   The Alg Inf Char construction uses the exp Char mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L287-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L287-L288

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.AlgInfChar.expChar_mem (p : ℤ × ℤ) : (expChar p : Multiplicative ℂ → ℂ) ∈ laurent := by sorry
