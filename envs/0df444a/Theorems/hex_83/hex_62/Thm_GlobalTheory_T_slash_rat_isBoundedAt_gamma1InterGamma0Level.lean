-- Prove2me | Theorems.hex_83.hex_62.Thm_GlobalTheory_T_slash_rat_isBoundedAt_gamma1InterGamma0Level
-- name    : GlobalTheory.T.slash_rat_isBoundedAt_gamma1InterGamma0Level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:17:16.964145+00:00
-- url     : https://prove2.me/theorems/8362f54b-0d9e-5016-bb8f-cb741ebd499f
-- title:
--   T: slash rat is Bounded At gamma1 Inter Gamma0 Level
-- statement:
--   The T construction uses the slash rat is Bounded At gamma1 Inter Gamma0 Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashRatIsBoundedAtGamma1InterGamma0LevelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashRatIsBoundedAtGamma1InterGamma0LevelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashRatIsBoundedAtGamma1InterGamma0Level
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashRatIsBoundedAtGamma1InterGamma0LevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.slash_rat_isBoundedAt_gamma1InterGamma0Level : ∀ (N l : ℕ) (k : ℤ) (g : GL (Fin 2) ℚ), 0 < N → 0 < l → 0 < (g.det : ℚ) → ∀ f : ModularForm (GlobalTheory.Hk.lev N l) k, ∀ c : OnePoint ℝ, IsCusp c (GlobalTheory.Hk.lev N l) → c.IsBoundedAt (⇑f ∣[k] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g)) k := by sorry
