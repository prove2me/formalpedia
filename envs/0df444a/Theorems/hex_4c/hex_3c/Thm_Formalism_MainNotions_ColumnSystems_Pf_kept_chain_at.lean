-- Prove2me | Theorems.hex_4c.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_chain_at
-- name    : Formalism.MainNotions.ColumnSystems.Pf.kept_chain_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:06:40.228174+00:00
-- url     : https://prove2.me/theorems/4c3c97f2-4184-5a91-9401-5a5951badb2f
-- title:
--   Pf: kept chain at
-- statement:
--   The Pf construction uses the kept chain at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L249-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CoarseDegreeRatioConsecutive.lean#L249-L251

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

theorem Formalism.MainNotions.ColumnSystems.Pf.kept_chain_at (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : KeptChainAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
