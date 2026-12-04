-- Prove2me | Theorems.hex_8f.hex_ef.Thm_P2M_GlobalTheory_KerRangeCount_gaussBin_succ_succ__0fabb09c5ef3
-- name    : P2M_GlobalTheory_KerRangeCount_gaussBin_succ_succ__0fabb09c5ef3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:23.995324+00:00
-- url     : https://prove2.me/theorems/8feff3ae-f30a-5eee-9ba0-acab1ca3c723
-- title:
--   P2 M Global Theory Ker Range Count gauss Bin succ succ  0fabb09c5ef3: P2 M Global Theory Ker Range Count gauss Bin succ succ  0fabb09c5ef3
-- statement:
--   The P2 M Global Theory Ker Range Count gauss Bin succ succ  0fabb09c5ef3 construction uses the P2 M Global Theory Ker Range Count gauss Bin succ succ  0fabb09c5ef3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L87-L94

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount

theorem P2M_GlobalTheory_KerRangeCount_gaussBin_succ_succ__0fabb09c5ef3 {q : ℕ} (hq : q ≠ 0) (n k : ℕ) :
    gaussBin q (n + 1) (k + 1) = q ^ (n - k) * gaussBin q n k + gaussBin q n (k + 1) := by sorry

alias «GlobalTheory».«KerRangeCount».«gaussBin_succ_succ'» := P2M_GlobalTheory_KerRangeCount_gaussBin_succ_succ__0fabb09c5ef3
