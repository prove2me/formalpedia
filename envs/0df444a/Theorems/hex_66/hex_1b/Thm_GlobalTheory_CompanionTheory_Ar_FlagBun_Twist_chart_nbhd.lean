-- Prove2me | Theorems.hex_66.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_nbhd
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chart_nbhd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:33:01.748682+00:00
-- url     : https://prove2.me/theorems/661b9e65-3806-47fb-8065-2c2aebec8d74
-- title:
--   Twist: chart nbhd
-- statement:
--   The Twist construction uses the chart nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L155-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L155-L164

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.chart_nbhd (h : CoordTie ℤ ξ x) {c : κ} (hc : x c ≠ 0) (q : Cpt ξ) (hqc : InChart ξ x c q)
    (W : X.Opens) (hW : q.1 ∈ W) :
    ∃ s : chartR x c, unitAt ξ q (s : Ω) ∧ ∀ q' : Cpt ξ, InChart ξ x c q' → unitAt ξ q' (s : Ω) → q'.1 ∈ W := by sorry
