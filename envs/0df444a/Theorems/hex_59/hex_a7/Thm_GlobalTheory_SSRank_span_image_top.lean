-- Prove2me | Theorems.hex_59.hex_a7.Thm_GlobalTheory_SSRank_span_image_top
-- name    : GlobalTheory.SSRank.span_image_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:19:32.576094+00:00
-- url     : https://prove2.me/theorems/59a760c7-1f3a-5ae5-9759-78726aa54896
-- title:
--   SSRank: span image top
-- statement:
--   The SSRank construction uses the span image top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L330-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L330-L338

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {k : Type} [Field k] {Γ : Type} [Group Γ]

theorem GlobalTheory.SSRank.span_image_top (m : ℕ) :
    Submodule.span (AlgebraicClosure k)
      ((fun v : Fin m → k => (algebraMap k (AlgebraicClosure k)) ∘ v) '' (⊤ : Submodule k (Fin m → k))) = ⊤ := by sorry
