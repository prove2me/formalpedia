-- Prove2me | Theorems.hex_5c.hex_2e.Thm_GlobalTheory_AdeleSplitP_finiteAdeleRingAway_ext
-- name    : GlobalTheory.AdeleSplitP.finiteAdeleRingAway_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:15:59.152802+00:00
-- url     : https://prove2.me/theorems/5c2ec396-79c4-4467-915a-53f2171b0235
-- title:
--   Adele Split P: finite Adele Ring Away ext
-- statement:
--   The Adele Split P construction uses the finite Adele Ring Away ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFiniteAdelesSplitAwayFromPrimePadic.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFiniteAdelesSplitAwayFromPrimePadic.lean#L50-L51

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_98.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFiniteAdelesSplitAwayFromPrimePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.AdeleSplitP
open GlobalTheory.LKTrip Rat.HeightOneSpectrum
attribute [local instance] GlobalTheory.AdeleSplitP._p2m_local_instance_a1390c31c6_11

theorem GlobalTheory.AdeleSplitP.finiteAdeleRingAway_ext {p : ℕ} {b c : AfP p} (h : ∀ w, AfP.eval w b = AfP.eval w c) : b = c := by sorry
