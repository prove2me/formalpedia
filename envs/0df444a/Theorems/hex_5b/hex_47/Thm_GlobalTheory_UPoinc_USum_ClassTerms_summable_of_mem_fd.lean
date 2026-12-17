-- Prove2me | Theorems.hex_5b.hex_47.Thm_GlobalTheory_UPoinc_USum_ClassTerms_summable_of_mem_fd
-- name    : GlobalTheory.UPoinc.USum.ClassTerms.summable_of_mem_fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:14:11.08999+00:00
-- url     : https://prove2.me/theorems/5b478f4a-3aa4-5f8c-b6f2-50aeb3e221ba
-- title:
--   Class Terms: summable of mem fd
-- statement:
--   The Class Terms construction uses the summable of mem fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeClassSumsOfTermsPrescribedNorms.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeClassSumsOfTermsPrescribedNorms.lean#L14-L24

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_16.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeClassSumsOfTermsPrescribedNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.USum GlobalTheory.UPoinc.USum.ClassTerms

theorem GlobalTheory.UPoinc.USum.ClassTerms.summable_of_mem_fd {p : ℕ} [Fact p.Prime] {I : Type} (M : Submodule ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] M] (f : I → PadicAlgCl p) (hf : ∀ i, f i ∈ M)
    (h0 : Tendsto (fun i => ‖f i‖) cofinite (𝓝 0)) : Summable f := by sorry
