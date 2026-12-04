-- Prove2me | Theorems.hex_ac.hex_b3.Thm_GlobalTheory_PsCo_PcEF_vandermonde_splits_compactNoncompact
-- name    : GlobalTheory.PsCo.PcEF.vandermonde_splits_compactNoncompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:45:12.575895+00:00
-- url     : https://prove2.me/theorems/acb3d5d3-034f-52d7-99af-f5c44de488a7
-- title:
--   Pc EF: vandermonde splits compact Noncompact
-- statement:
--   The Pc EF construction uses the vandermonde splits compact Noncompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeSplitsCompactNoncompact.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeSplitsCompactNoncompact.lean#L78-L86

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_1e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSplitsCompactNoncompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
open Finset
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open VandermondeCompactNoncompactSplit

theorem GlobalTheory.PsCo.PcEF.vandermonde_splits_compactNoncompact : VdmSplit := by sorry
