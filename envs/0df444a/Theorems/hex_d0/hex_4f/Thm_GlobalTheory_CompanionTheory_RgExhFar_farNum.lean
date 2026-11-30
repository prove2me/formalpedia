-- Prove2me | Theorems.hex_d0.hex_4f.Thm_GlobalTheory_CompanionTheory_RgExhFar_farNum
-- name    : GlobalTheory.CompanionTheory.RgExhFar.farNum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:29.91846+00:00
-- url     : https://prove2.me/theorems/d04f119b-97b3-5b25-a7f0-86d5f4e14dd2
-- title:
--   Rg Exh Far: far Num
-- statement:
--   The Rg Exh Far construction uses the far Num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/TotalBound.lean#L91-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/TotalBound.lean#L91-L210

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_ed.hex_75.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TotalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFar
open CompanionTheory.RgExh.U

theorem GlobalTheory.CompanionTheory.RgExhFar.farNum : FarNum := by sorry
