-- Prove2me | Theorems.hex_c3.hex_97.Thm_GlobalTheory_ChainStepSupp_reGL_torusElt
-- name    : GlobalTheory.ChainStepSupp.reGL_torusElt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:36:59.728501+00:00
-- url     : https://prove2.me/theorems/c3978642-5a11-513f-bc8e-b0fbe0b73081
-- title:
--   Chain Step Supp: re GL torus Elt
-- statement:
--   The Chain Step Supp construction uses the re GL torus Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SupportParahoricBiTransformingDoubleCosets.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SupportParahoricBiTransformingDoubleCosets.lean#L44-L51

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_a1.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SupportParahoricBiTransformingLeviDoubleCoset
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection
  GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
open GlobalTheory GlobalTheory.ChainStepSupp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open MeasureTheory ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ChainStepSupp.reGL_torusElt {m n : Type} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (ϖ : kˣ) (f : m → ℤ) :
    _root_.GlobalTheory.ChainStepSupp.reGL k e (_root_.GlobalTheory.GLDoubling.torusElt k m ϖ f) =
      _root_.GlobalTheory.GLDoubling.torusElt k n ϖ (f ∘ e.symm) := by sorry
