-- Prove2me | Theorems.hex_52.hex_9b.Thm_GlobalTheory_UnipKill_isUStab_pow
-- name    : GlobalTheory.UnipKill.isUStab_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:47:49.603849+00:00
-- url     : https://prove2.me/theorems/529b98d4-4cec-5b66-94af-5d4aef9e41ef
-- title:
--   Unip Kill: is UStab pow
-- statement:
--   The Unip Kill construction uses the is UStab pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PowMemArithmeticSubgroupOfStabilizer.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PowMemArithmeticSubgroupOfStabilizer.lean#L21-L26

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_11.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowMemArithmeticSubgroupOfStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
open ReciprocityTheory.ChartRestriction.G.FD NumberField

theorem GlobalTheory.UnipKill.isUStab_pow {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
    {G : Matrix (Fin N) (Fin N) E} {Λ : Submodule (𝓞 E) (Fin N → E)} {g : GL (Fin N) E}
    (hg : IsUStab G Λ g) (n : ℕ) : IsUStab G Λ (g ^ n) := by sorry
