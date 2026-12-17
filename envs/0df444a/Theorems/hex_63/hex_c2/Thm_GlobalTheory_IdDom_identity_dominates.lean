-- Prove2me | Theorems.hex_63.hex_c2.Thm_GlobalTheory_IdDom_identity_dominates
-- name    : GlobalTheory.IdDom.identity_dominates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:20:57.356098+00:00
-- url     : https://prove2.me/theorems/63c27f8b-84ce-575d-97d8-decbf9a9a31e
-- title:
--   Id Dom: identity dominates
-- statement:
--   The Id Dom construction uses the identity dominates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PoincareSeriesIdentityTermDominates.lean#L40-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PoincareSeriesIdentityTermDominates.lean#L40-L241

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_54.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizerStatement
import Definitions.hex_5c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LongElementEmbeddingNormStatement
import Definitions.hex_dc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBoundStatement
import Definitions.hex_d4.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldTsumAlongSubgroupStatement
import Definitions.hex_84.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRealPlacesMatrixCoefficientProductStatement
import Definitions.hex_93.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenCongruenceEmbeddingStatement
import Definitions.hex_60.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalImageRationalPointMulVecStatement
import Definitions.hex_fc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumLongVectorsDecayWeightLeStatement
import Definitions.hex_bf.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesIdentityTermDominates
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IdDom
set_option maxHeartbeats 1600000

theorem GlobalTheory.IdDom.identity_dominates : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (Y V : HSp D) (d : HermitianOrthogonalExtensionData Y V 1 1) (S S' : D.what₂.Tau → SPar) (M₀ : DSModel Y S') (M : DSModel V S) (p : Pack M₀ M) (Q : ℝ), p.Base d → ∀ (Λ : Lat Y) (𝔪 : Ideal (𝓞 D.host.E)), IsSelfDualC Y Λ → 𝔪 ≠ ⊥ → ∀ (v : GlobalTheory.Unf.Vol Y) (φ : GA D Y → ℂ) (c : ℂ) (b s : ℝ) (x : GA D Y), GlobalTheory.Unf.IsContAut Y φ → (∀ h, ‖φ h‖ ≤ b) → b / 2 < ‖φ x‖ → 0 ≤ s → s ≤ 1 → Long θ p.A Λ x s → p.AdelicAt θ d Q (d.lat Λ fun _ => 1) 𝔪 v.μ φ c → 2 * Real.exp (Q + (6 * (V.rank : ℝ) + 9) * Fintype.card D.what₂.Tau) ≤ s ^ Fintype.card D.what₂.Tau * Real.sqrt (Ideal.absNorm 𝔪) → 1 < s ^ Fintype.card D.what₂.Tau * Real.sqrt (Ideal.absNorm 𝔪) → ∫ h in v.𝓕, poin θ M (congLev D.sp.cm V.gram (d.lat Λ fun _ => 1) 𝔪) (p.v θ) (stabilizerEmbedding d x⁻¹) (p.v θ) (stabilizerEmbedding d h) * φ h ∂v.μ ≠ 0 := by sorry
