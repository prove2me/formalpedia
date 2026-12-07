-- Prove2me | Theorems.hex_d9.hex_7b.Thm_PositivityTheory_SiegelWeilFormula_GFac_herm_split
-- name    : PositivityTheory.SiegelWeilFormula.GFac.herm_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:48.380868+00:00
-- url     : https://prove2.me/theorems/d97b91a4-37a1-53cd-b122-4321cd28719f
-- title:
--   GFac: herm split
-- statement:
--   The GFac construction uses the herm split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/MeasurableSetLatHLoc.lean#L43-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/MeasurableSetLatHLoc.lean#L43-L161

import Definitions.hex_cb.hex_fd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_MapRestrictIntH
import Definitions.hex_0e.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_MeasurableSetLatHLoc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GFac
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open PositivityTheory.SiegelWeilFormula.Gen
open GlobalTheory.CompanionTheory.SiegelND.Coef (hermInf hermFin hermV latH intH)
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.GFac.herm_split (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ) (n d : ℕ)
    (bs : Module.Basis (Fin d) F E) (ν : Measure (HermR (AF F) σ n)) (hν : SdHerm F E σ (AF F) ψ n ν)
    (νi : Measure (HermR (Ainf F) σ n)) (hνi : SdHerm F E σ (Ainf F) (psiInf F ψ) n νi)
    (νv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (HermR (Fv F v) σ n))
    (hνv : ∀ v, SdHerm F E σ (Fv F v) (psiV F ψ v) n (νv v)) :
    ∃ S₀ : Finset (HeightOneSpectrum (𝓞 F)), ∀ S, S₀ ⊆ S →
      ∀ (gi : HermR (Ainf F) σ n → ℂ) (g : ∀ v : HeightOneSpectrum (𝓞 F), HermR (Fv F v) σ n → ℂ),
        (∀ v ∈ S, AEStronglyMeasurable (g v) (νv v)) →
        ∫ b in UH σ bs n S, gi (hermInf σ b) * ∏ v ∈ S, g v (hermV σ v (hermFin σ b)) ∂ν =
          (∫ x, gi x ∂νi) * ∏ v ∈ S, ∫ x, g v x ∂(νv v) := by sorry
