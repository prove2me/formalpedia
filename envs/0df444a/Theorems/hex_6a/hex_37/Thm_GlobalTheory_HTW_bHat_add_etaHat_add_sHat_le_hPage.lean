-- Prove2me | Theorems.hex_6a.hex_37.Thm_GlobalTheory_HTW_bHat_add_etaHat_add_sHat_le_hPage
-- name    : GlobalTheory.HTW.bHat_add_etaHat_add_sHat_le_hPage
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:18:13.924364+00:00
-- url     : https://prove2.me/theorems/6a373d97-b4e1-5444-b6c8-06f2ebd01424
-- title:
--   HTW: b Hat add eta Hat add s Hat le h Page
-- statement:
--   The HTW construction uses the b Hat add eta Hat add s Hat le h Page property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RoundedSizesSumLePageHeight.lean#L10-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RoundedSizesSumLePageHeight.lean#L10-L36

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_8b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLePageHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.bHat_add_etaHat_add_sHat_le_hPage {D : D7} (L : SizeData₂ D) (C : ℝ) (h : Roomy L C) :
    (bHat L : ℝ) + (etaHat L : ℝ) + (sHat L : ℝ) ≤ hPage L := by sorry
