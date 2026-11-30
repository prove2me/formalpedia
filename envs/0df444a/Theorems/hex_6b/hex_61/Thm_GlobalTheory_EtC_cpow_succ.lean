-- Prove2me | Theorems.hex_6b.hex_61.Thm_GlobalTheory_EtC_cpow_succ
-- name    : GlobalTheory.EtC.cpow_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:53:55.15386+00:00
-- url     : https://prove2.me/theorems/6b617707-981d-590e-8f61-21316a78ad76
-- title:
--   Et C: cpow succ
-- statement:
--   The Et C construction uses the cpow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PullHlComp.lean#L123-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PullHlComp.lean#L123-L124

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.cpow_succ (q : ℕ) {E : Spc} (x : Ht q E 2 1) (k : ℕ) :
    cpow q x (k + 1) = (cup q (cpow q x k) x).cast (by push_cast; ring) (by push_cast; ring) := by sorry
