-- Prove2me | Theorems.hex_4b.hex_2d.Thm_GlobalTheory_ArchTens_Unfold_exists_box
-- name    : GlobalTheory.ArchTens.Unfold.exists_box
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:34:39.105617+00:00
-- url     : https://prove2.me/theorems/4b2d9ca0-c134-54eb-894c-a89c48598872
-- title:
--   Unfold: exists box
-- statement:
--   The Unfold construction uses the exists box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DataBoundOfHalfFlip.lean#L227-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DataBoundOfHalfFlip.lean#L227-L254

import Mathlib
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_af.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlip
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchTens GlobalTheory.ArchTens.Unfold
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj GlobalTheory.SumSize Formalism.BasicNotions
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : D7} (σ : D.what₂.LL →+* ℂ)

theorem GlobalTheory.ArchTens.Unfold.exists_box {G : Grid k} (hs : 1 ≤ G.s) (ψ : AddChar k Circle) {ϖ : kˣ} (hϖ : IsUnif ϖ) {a e : ℕ} {g : G.VertexGroup}
    (hg : IsDiag G ϖ a g) {T : G.Args → ℂ} (hT : G.IsTensor ϖ e (oppositePath G.m) T) (x : ColArgs G) (y : RowArgs G) :
    ∃ c : Vars G, ∀ v, flatIntegrand hs ψ (moved G false g T) x y v ≠ 0 → ∀ j rs, c j rs + v j rs ∈ cball (ϖ ^ a)⁻¹ := by sorry
