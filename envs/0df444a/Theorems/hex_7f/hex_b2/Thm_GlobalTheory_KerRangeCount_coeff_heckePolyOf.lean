-- Prove2me | Theorems.hex_7f.hex_b2.Thm_GlobalTheory_KerRangeCount_coeff_heckePolyOf
-- name    : GlobalTheory.KerRangeCount.coeff_heckePolyOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:08:23.636975+00:00
-- url     : https://prove2.me/theorems/7fb22bd8-7ce8-5db9-a553-51b97ebf5684
-- title:
--   Ker Range Count: coeff hecke Poly Of
-- statement:
--   The Ker Range Count construction uses the coeff hecke Poly Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L18-L25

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

theorem GlobalTheory.KerRangeCount.coeff_heckePolyOf {L : Type} [Field L] (n q : ℕ) (a : ℕ → L) (ha : ∀ j, n < j → a j = 0)
    (d : ℕ) : (heckePolyOf n q a).coeff d = (-1) ^ d * (q : L) ^ (d * (d - 1) / 2) * a d := by sorry
