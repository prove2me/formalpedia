-- Prove2me | Theorems.hex_85.hex_93.Thm_Formalism_MainNotions_ColumnSystems_Pf_inter_strip
-- name    : Formalism.MainNotions.ColumnSystems.Pf.inter_strip
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:25:35.634043+00:00
-- url     : https://prove2.me/theorems/859355a1-5d90-5f07-a718-c1b4908cf379
-- title:
--   Pf: inter strip
-- statement:
--   The Pf construction uses the inter strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L67-L77

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.inter_strip {r : ℕ} {mu : Fin (r + 1) → ℤ} {lam : Fin r → ℤ} (h : Inter mu lam) :
    Strip lam (fun t : Fin r => mu t.succ) ((∑ t, lam t - ∑ t : Fin r, mu t.succ).toNat) ∧
      0 ≤ ∑ t, lam t - ∑ t : Fin r, mu t.succ ∧ ∀ t : Fin r, t.val = 0 → lam t ≤ mu 0 := by sorry
