-- Prove2me | Theorems.hex_80.hex_53.Thm_LevelTowerAlt_LocalPrimeBound_const_int
-- name    : LevelTowerAlt.LocalPrimeBound.const_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:51:23.288935+00:00
-- url     : https://prove2.me/theorems/8053a11a-2791-52b5-a6a1-6ada0dae864a
-- title:
--   Local Prime Bound: const int
-- statement:
--   The Local Prime Bound construction uses the const int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NormBound.lean#L39-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NormBound.lean#L39-L88

import Mathlib
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Definitions.hex_3a.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PRootsOfUnityValuation
import Definitions.hex_42.hex_40.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open LevelTowerAlt LevelTowerAlt.LocalPrimeBound
variable {L : Type} [Field L] [NumberField L]

theorem LevelTowerAlt.LocalPrimeBound.const_int {p : ℕ} (hp : p.Prime) {r : L} (h2 : p = 2 → r = 4) (hodd : p ≠ 2 → IsPrimitiveRoot (r + 1) p) :
    ∃ k : 𝓞 L, algebraMap (𝓞 L) L k = r ∧ k ≠ 0 ∧
      Real.log (Ideal.absNorm (Ideal.span {k})) ≤ Module.finrank ℚ L * (2 * (Real.log p / ((p : ℝ) - 1))) := by sorry
