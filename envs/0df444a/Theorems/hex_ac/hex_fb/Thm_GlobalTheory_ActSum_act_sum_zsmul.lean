-- Prove2me | Theorems.hex_ac.hex_fb.Thm_GlobalTheory_ActSum_act_sum_zsmul
-- name    : GlobalTheory.ActSum.act_sum_zsmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:21:28.265374+00:00
-- url     : https://prove2.me/theorems/acfb1dac-2189-4586-9689-4b4fc9f70f7c
-- title:
--   Act Sum: act sum zsmul
-- statement:
--   The Act Sum construction uses the act sum zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingActionOnGroupSchemeIntCombinationEqProdZpow.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingActionOnGroupSchemeIntCombinationEqProdZpow.lean#L10-L17

import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_c1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionOnGroupSchemeIntCombinationEqProdZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ActSum

theorem GlobalTheory.ActSum.act_sum_zsmul : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (O : Type) [Ring O] (act : O → (A ⟶ A)), IsRAct A act → ∀ (r : ℕ) (e : Fin r → O) (c : Fin r → ℤ), act (∑ k, c k • e k) = ∏ k, act (e k) ^ c k := by sorry
