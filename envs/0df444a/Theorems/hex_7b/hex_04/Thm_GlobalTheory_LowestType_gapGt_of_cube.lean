-- Prove2me | Theorems.hex_7b.hex_04.Thm_GlobalTheory_LowestType_gapGt_of_cube
-- name    : GlobalTheory.LowestType.gapGt_of_cube
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:09.879896+00:00
-- url     : https://prove2.me/theorems/7b04bd01-a7d1-5559-abb8-62fde5374007
-- title:
--   Lowest Type: gap Gt of cube
-- statement:
--   The Lowest Type construction uses the gap Gt of cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EmbedsOfLowestType.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EmbedsOfLowestType.lean#L22-L27

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_ee.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightIsoOfEqualCasimirStatement
import Definitions.hex_8e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.LowestType

theorem GlobalTheory.LowestType.gapGt_of_cube {p q : ℕ} {lam : Ix p q → ℚ} (hg : GapGt lam (((p + q : ℕ) : ℝ) ^ 3))
    {h : ℝ} (hh : (2 : ℝ) ≤ ((p + q : ℕ) : ℝ) → h ≤ ((p + q : ℕ) : ℝ) ^ 3) : GapGt lam h := by sorry
