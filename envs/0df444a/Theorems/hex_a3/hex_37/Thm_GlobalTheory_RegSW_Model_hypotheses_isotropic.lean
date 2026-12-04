-- Prove2me | Theorems.hex_a3.hex_37.Thm_GlobalTheory_RegSW_Model_hypotheses_isotropic
-- name    : GlobalTheory.RegSW.Model.hypotheses_isotropic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:09.266425+00:00
-- url     : https://prove2.me/theorems/a337b5eb-fb7e-5937-8c38-328dc883a7f0
-- title:
--   Model: hypotheses isotropic
-- statement:
--   The Model construction uses the hypotheses isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SphericalSectionOfMemCompact.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SphericalSectionOfMemCompact.lean#L84-L95

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSW GlobalTheory.RegSW.Model

theorem GlobalTheory.RegSW.Model.hypotheses_isotropic (D : D7) : ∃ (ψ : AddChar (AF D.host.F) ℂ) (V T T' T₀ : HSp D) (t r' : ℕ)
    (_ : HypDec T T' t) (_ : HypDec T' T₀ r'), IsStdChar D ψ (-1) ∧
    T.rank + T'.rank = 2 * V.rank ∧ T'.rank < T.rank ∧ 0 < T'.rank ∧ IsAniso T₀ ∧ 0 < r' ∧ ¬ IsAniso T' ∧
    (∃ a, IsMaj V a) ∧ (∃ b', IsMaj T' b') ∧ (∃ θ : InfFam D, IsInfFam θ) ∧
    (∃ μ₀ 𝓕₀, IsCovolOne (ratL T V) μ₀ 𝓕₀) ∧ (∃ μ₁ 𝓕₁, IsCovolOne (ratMx D t (dblSp V).rank) μ₁ 𝓕₁) ∧
    (∃ m : Measure (GA D T'), m.IsHaarMeasure) ∧
    ∃ b, IsMaj T b ∧ ∃ ν : Measure (Kmax T b), ν.IsHaarMeasure ∧ IsProbabilityMeasure ν := by sorry
