-- Prove2me | Theorems.hex_5b.hex_25.Thm_GlobalTheory_KerRangeCount_gaussBin_add
-- name    : GlobalTheory.KerRangeCount.gaussBin_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:02:22.216985+00:00
-- url     : https://prove2.me/theorems/5b2564c5-5213-5423-a9f1-377f1f05e269
-- title:
--   Ker Range Count: gauss Bin add
-- statement:
--   The Ker Range Count construction uses the gauss Bin add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L68-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L68-L85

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

theorem GlobalTheory.KerRangeCount.gaussBin_add {q : ℕ} (hq : q ≠ 0) (t m e : ℕ) : gaussBin q (t + m) e =
    ∑ l ∈ Finset.range (e + 1), q ^ ((e - l) * (m - l)) * gaussBin q t (e - l) * gaussBin q m l := by sorry
