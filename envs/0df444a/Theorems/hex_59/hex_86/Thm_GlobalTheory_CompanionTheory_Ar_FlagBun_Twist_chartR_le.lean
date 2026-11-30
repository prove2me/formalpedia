-- Prove2me | Theorems.hex_59.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chartR_le
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chartR_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:15:06.169157+00:00
-- url     : https://prove2.me/theorems/5986b08d-95d0-49ec-84ee-a2b32b9690be
-- title:
--   Twist: chart R le
-- statement:
--   The Twist construction uses the chart R le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L108-L109

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chartR_le (h : CoordTie ℤ ξ x) {c : κ} (hc : x c ≠ 0) {a : Ω} (ha : a ∈ chartR x c) {q : Cpt ξ}
    (hq : InChart ξ x c q) : a ∈ regAt ξ q := by sorry
