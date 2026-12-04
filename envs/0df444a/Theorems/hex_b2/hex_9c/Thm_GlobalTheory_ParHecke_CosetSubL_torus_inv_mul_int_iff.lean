-- Prove2me | Theorems.hex_b2.hex_9c.Thm_GlobalTheory_ParHecke_CosetSubL_torus_inv_mul_int_iff
-- name    : GlobalTheory.ParHecke.CosetSubL.torus_inv_mul_int_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:20.042569+00:00
-- url     : https://prove2.me/theorems/b29c8bf0-ebd2-5098-995c-485898af9d68
-- title:
--   Coset Sub L: torus inv mul int iff
-- statement:
--   The Coset Sub L construction uses the torus inv mul int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumIntegralIndicatorCosetsSubspacesContaining.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SumIntegralIndicatorCosetsSubspacesContaining.lean#L133-L143

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsSubspacesContaining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSubL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.ParHecke.CosetSubL.torus_inv_mul_int_iff {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (s : Finset n) (M : Matrix n m 𝒪[k]) :
    (∀ i j, (((torusElt k n ϖ (indic s))⁻¹).1 * inc M) i j ∈ 𝒪[k]) ↔ projE 𝓀[k] s * red M = 0 := by sorry
