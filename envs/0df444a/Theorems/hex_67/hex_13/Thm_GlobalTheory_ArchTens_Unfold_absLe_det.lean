-- Prove2me | Theorems.hex_67.hex_13.Thm_GlobalTheory_ArchTens_Unfold_absLe_det
-- name    : GlobalTheory.ArchTens.Unfold.absLe_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:32:13.337719+00:00
-- url     : https://prove2.me/theorems/67132292-aac6-5fbb-8f63-96b69e59ab7d
-- title:
--   Unfold: abs Le det
-- statement:
--   The Unfold construction uses the abs Le det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DataBoundOfHalfFlip.lean#L180-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DataBoundOfHalfFlip.lean#L180-L198

import Mathlib
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_af.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlip
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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

theorem GlobalTheory.ArchTens.Unfold.absLe_det {G : Grid k} {ϖ : kˣ} (hϖ : IsUnif ϖ) {a N : ℕ} {g : G.VertexGroup} (hg : IsDiag G ϖ a g)
    (h : ((Real.sqrt (resCard k) : ℝ) : ℂ) ∈ Set.range D.what₂.embLL) {X : ℕ × ℕ} (hX : G.rank X ≤ N) {r : ℕ} (hr : r ≤ N) :
    AbsLe σ (apow (gdet (g X))⁻¹ ((r : ℂ) / 2)) (a * N ^ 2 * (Real.log (resCard k) / 2)) ∧
      AbsLe σ (apow (gdet (g X))⁻¹ (-(r : ℂ) / 2)) (a * N ^ 2 * (Real.log (resCard k) / 2)) := by sorry
