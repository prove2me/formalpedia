-- Prove2me | Theorems.hex_ce.hex_8c.Thm_GlobalTheory_LogDR_WedgeMul_prod_perm_sign
-- name    : GlobalTheory.LogDR.WedgeMul.prod_perm_sign
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:42:38.54075+00:00
-- url     : https://prove2.me/theorems/ce8cf692-a8a9-5a07-9854-695ef708415d
-- title:
--   Wedge Mul: prod perm sign
-- statement:
--   The Wedge Mul construction uses the prod perm sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogDifferentialMulLogCoordinateWedge.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogDifferentialMulLogCoordinateWedge.lean#L6-L21

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDifferentialMulLogCoordinateWedge
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.WedgeMul

theorem GlobalTheory.LogDR.WedgeMul.prod_perm_sign {A : Type} [Ring A] {α : Type} (f : α → A)
    (hf : ∀ a b, f a * f b = -(f b * f a)) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (l₁.map f).prod = ε • (l₂.map f).prod := by sorry
