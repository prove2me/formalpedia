-- Prove2me | Theorems.hex_c1.hex_03.Thm_GroundTheory_Global_existsUnique_prod_mul_I_of_re_eq_zero
-- name    : GroundTheory.Global.existsUnique_prod_mul_I_of_re_eq_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:56:38.793503+00:00
-- url     : https://prove2.me/theorems/c103db7c-b658-46b0-afac-ba24763f6014
-- title:
--   Global: exists Unique prod mul I of re eq zero
-- statement:
--   The Global construction uses the exists Unique prod mul I of re eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ArchCharsUnitary.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ArchCharsUnitary.lean#L23-L35

import Mathlib
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_d1.hex_5a.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnits
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Complex

theorem GroundTheory.Global.existsUnique_prod_mul_I_of_re_eq_zero {α : Type*} {P : α × ℂ → Prop}
    (h : ∃! p, P p) (hre : ∀ p, P p → p.2.re = 0) :
    ∃! q : α × ℝ, P (q.1, (q.2 : ℂ) * I) := by sorry
