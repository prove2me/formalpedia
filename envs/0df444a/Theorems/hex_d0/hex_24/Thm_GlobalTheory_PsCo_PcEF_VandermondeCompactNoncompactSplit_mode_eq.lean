-- Prove2me | Theorems.hex_d0.hex_24.Thm_GlobalTheory_PsCo_PcEF_VandermondeCompactNoncompactSplit_mode_eq
-- name    : GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit.mode_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:51.327721+00:00
-- url     : https://prove2.me/theorems/d0248495-a91d-5dbc-9c0a-f73d50a2cb57
-- title:
--   Vandermonde Compact Noncompact Split: mode eq
-- statement:
--   The Vandermonde Compact Noncompact Split construction uses the mode eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeSplitsCompactNoncompact.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeSplitsCompactNoncompact.lean#L29-L33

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
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.VandermondeCompactNoncompactSplit.mode_eq (ε : Fin n → Bool) (t : Fin n → ℂ) :
    (∏ x : GlobalTheory.PsCo.Pc1.Mode ε, (t x.1.1 - t x.1.2)) =
      ∏ x : Fin n × Fin n, if ε x.1 = true ∧ ε x.2 = false then t x.1 - t x.2 else 1 := by sorry
