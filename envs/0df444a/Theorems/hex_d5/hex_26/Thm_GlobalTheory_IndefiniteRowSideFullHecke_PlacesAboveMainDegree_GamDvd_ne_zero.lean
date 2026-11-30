-- Prove2me | Theorems.hex_d5.hex_26.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlacesAboveMainDegree_GamDvd_ne_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PlacesAboveMainDegree.GamDvd.ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:13.319887+00:00
-- url     : https://prove2.me/theorems/d526953a-d16f-50d5-b5bb-cc332a36fcf5
-- title:
--   Gam Dvd: ne zero
-- statement:
--   The Gam Dvd construction uses the ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BracketAbsoluteSums.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BracketAbsoluteSums.lean#L127-L132

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_39.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BracketAbsoluteSums
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlacesAboveMainDegree
open Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits NumberField

theorem GlobalTheory.IndefiniteRowSideFullHecke.PlacesAboveMainDegree.GamDvd.ne_zero {D : D7} (h : GamDvd D) (u : D.what₂.Word) : (D.mem u).C.DGam ≠ 0 := by sorry
