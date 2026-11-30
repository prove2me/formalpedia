-- Prove2me | Theorems.hex_88.hex_96.Thm_GroundTheory_Global_Elliptic_weierstrassCurve_j_eq_iff
-- name    : GroundTheory.Global.Elliptic.weierstrassCurve_j_eq_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T07:49:26.136305+00:00
-- url     : https://prove2.me/theorems/88960851-de49-47f3-9148-3102c8470a42
-- title:
--   Elliptic: weierstrass Curve j eq iff
-- statement:
--   The Elliptic construction uses the weierstrass Curve j eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/JInvariantHomothety.lean#L201-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/JInvariantHomothety.lean#L201-L219

import Mathlib
import Definitions.hex_4f.hex_42.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariant
import Definitions.hex_c3.hex_ef.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationEisenstein
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology Set
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic

theorem GroundTheory.Global.Elliptic.weierstrassCurve_j_eq_iff {L L' : PeriodPair} :
    (weierstrassCurve L).j = (weierstrassCurve L').j ↔
      ∃ c : ℂ, c ≠ 0 ∧ (L'.lattice : Set ℂ) = (c * ·) '' L.lattice := by sorry
