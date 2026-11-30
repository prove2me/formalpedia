-- Prove2me | Theorems.hex_4c.hex_51.Thm_Formalism_MainNotions_ColumnSystems_Pf_strip_tail
-- name    : Formalism.MainNotions.ColumnSystems.Pf.strip_tail
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:20.195986+00:00
-- url     : https://prove2.me/theorems/4c518705-7cc8-59f0-9c4d-4e64ba128886
-- title:
--   Pf: strip tail
-- statement:
--   The Pf construction uses the strip tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L49-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L49-L65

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

theorem Formalism.MainNotions.ColumnSystems.Pf.strip_tail {r : ℕ} {nu mu : Fin (r + 1) → ℤ} {g : ℕ} (h : Strip nu mu g) :
    Strip (fun t : Fin r => nu t.succ) (fun t : Fin r => mu t.succ)
        ((∑ t : Fin r, nu t.succ - ∑ t : Fin r, mu t.succ).toNat) ∧
      0 ≤ ∑ t : Fin r, nu t.succ - ∑ t : Fin r, mu t.succ ∧
      (nu 0 - mu 0) + (∑ t : Fin r, nu t.succ - ∑ t : Fin r, mu t.succ) = (g : ℤ) ∧ mu 0 ≤ nu 0 ∧
      ∀ t : Fin r, t.val = 0 → nu t.succ ≤ mu 0 := by sorry
