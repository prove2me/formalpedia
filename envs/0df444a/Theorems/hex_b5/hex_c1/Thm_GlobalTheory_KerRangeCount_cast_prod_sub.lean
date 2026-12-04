-- Prove2me | Theorems.hex_b5.hex_c1.Thm_GlobalTheory_KerRangeCount_cast_prod_sub
-- name    : GlobalTheory.KerRangeCount.cast_prod_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:45.38328+00:00
-- url     : https://prove2.me/theorems/b5c127d3-2d0e-5081-8a20-d2165678e32e
-- title:
--   Ker Range Count: cast prod sub
-- statement:
--   The Ker Range Count construction uses the cast prod sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L145-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L145-L152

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

theorem GlobalTheory.KerRangeCount.cast_prod_sub {q : ℕ} (hq : q ≠ 0) {n a : ℕ} (h : a ≤ n) :
    ((∏ i ∈ Finset.range a, (q ^ n - q ^ i) : ℕ) : ℤ) = ∏ i ∈ Finset.range a, ((q : ℤ) ^ n - q ^ i) := by sorry
