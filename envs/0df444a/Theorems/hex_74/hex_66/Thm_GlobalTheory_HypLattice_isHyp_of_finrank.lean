-- Prove2me | Theorems.hex_74.hex_66.Thm_GlobalTheory_HypLattice_isHyp_of_finrank
-- name    : GlobalTheory.HypLattice.isHyp_of_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:54:53.811935+00:00
-- url     : https://prove2.me/theorems/7466903a-706b-5e0f-9eeb-e227e16e482f
-- title:
--   Hyp Lattice: is Hyp of finrank
-- statement:
--   The Hyp Lattice construction uses the is Hyp of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L192-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L192-L211

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {Y : HSpace E} {ρ : ℕ}
variable {U : Submodule E Y.V} {e f : Fin ρ → Y.V}

theorem GlobalTheory.HypLattice.isHyp_of_finrank (ee : ∀ i j, Y.hT (e i) (e j) = 0) (ff : ∀ i j, Y.hT (f i) (f j) = 0)
    (fe : ∀ i j, Y.hT (f i) (e j) = if i = j then 1 else 0)
    (hU : ∀ y ∈ U, ∀ i, Y.hT (e i) y = 0 ∧ Y.hT (f i) y = 0)
    (hr : Y.rank ≤ Module.finrank E U + 2 * ρ) : IsHyp Y U e f := by sorry
