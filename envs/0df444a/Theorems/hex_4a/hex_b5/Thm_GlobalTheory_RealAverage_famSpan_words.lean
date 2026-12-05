-- Prove2me | Theorems.hex_4a.hex_b5.Thm_GlobalTheory_RealAverage_famSpan_words
-- name    : GlobalTheory.RealAverage.famSpan_words
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:44:07.020048+00:00
-- url     : https://prove2.me/theorems/4ab57657-a899-5115-9147-2876d26f152a
-- title:
--   Real Average: fam Span words
-- statement:
--   The Real Average construction uses the fam Span words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsSmoothAutomorphicFunctionCompactFamilyAverage.lean#L222-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsSmoothAutomorphicFunctionCompactFamilyAverage.lean#L222-L232

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_ab.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSizeRWordNeTopOfLe
import Definitions.hex_78.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactAverageSmoothFamilyClosedUnderDerivativesStatement
import Definitions.hex_b2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSmoothAutomorphicFunctionCompactFamilyAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RealAverage
open GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.RealTranslate
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {τ : D.what₂.Tau}
  {K : Type} [TopologicalSpace K] {κ : K → Matrix (Fin V.rank) (Fin V.rank) ℂ}

theorem GlobalTheory.RealAverage.famSpan_words {𝒟 : Set (GA D V → ℂ)} (hθ : IsInfFam θ) (hκ : Continuous κ)
    (hU : ∀ k, κ k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) (h𝒟 : ∀ ψ ∈ 𝒟, IsAutFunSm θ V ψ)
    (hR : ∀ ψ ∈ 𝒟, ∀ τ' X, X ∈ lieAt V τ' → Rder θ V τ' X ψ ∈ 𝒟) {F : K → GA D V → ℂ}
    (hF : F ∈ famSpan θ V τ κ 𝒟) (l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ))
    (hl : ∀ p ∈ l, p.2 ∈ lieAt V p.1) :
    (fun k => l.foldr (fun p f => Rder θ V p.1 p.2 f) (F k)) ∈ famSpan θ V τ κ 𝒟 := by sorry
