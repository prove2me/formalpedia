-- Prove2me | Theorems.hex_57.hex_ca.Thm_GlobalTheory_Count_PerpStep_perp_key
-- name    : GlobalTheory.Count.PerpStep.perp_key
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:35:18.064643+00:00
-- url     : https://prove2.me/theorems/57cacc4a-0608-5ad4-823a-b6255c268fa2
-- title:
--   Perp Step: perp key
-- statement:
--   The Perp Step construction uses the perp key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrthogonalCanonicalFiltrationStepsAutPoint.lean#L128-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrthogonalCanonicalFiltrationStepsAutPoint.lean#L128-L187

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.PerpStep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}

theorem GlobalTheory.Count.PerpStep.perp_key [IsTotallyComplex K] {J : Matrix (Fin n) (Fin n) K}
    (hJ : Formalism.UG.IsHerm (starRingEnd K) J) (hdet : J.det ≠ 0)
    (hs : ∀ (φ : K →+* ℂ) (a : K), φ (star a) = starRingEnd ℂ (φ a))
    (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ v, IsUnit (X v).det)
    (hXJ : ∀ v, ∃ ε, (X v)ᴴ * J.map v.embedding * X v = Jm ε)
    (A : Submodule (𝓞 K) (Fin n → K)) (hA : A.FG) (hsp : Submodule.span K (A : Set (Fin n → K)) = ⊤)
    (hd : ∀ y, y ∈ A ↔ ∀ z ∈ A, Formalism.UG.hform (starRingEnd K) J z y ∈ (algebraMap (𝓞 K) K).range)
    (S : Submodule (𝓞 K) (Fin n → K)) (hS : IsSat (Formalism.HermitianLatticesTheory.realize (Pi.basisFun K (Fin n)) X) A S) :
    rkK (perp J A S) + rkK S = n ∧
      ht (Pi.basisFun K (Fin n)) X (perp J A S) * ht (Pi.basisFun K (Fin n)) X A =
        ht (Pi.basisFun K (Fin n)) X S := by sorry
