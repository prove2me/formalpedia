-- Prove2me | Theorems.hex_4d.hex_ce.Thm_GlobalTheory_CompanionTheory_CMMirror_mirData_map
-- name    : GlobalTheory.CompanionTheory.CMMirror.mirData_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:25:41.79663+00:00
-- url     : https://prove2.me/theorems/4dce1c14-6ed4-5ace-bb31-e2d029e4a0fa
-- title:
--   CMMirror: mir Data map
-- statement:
--   The CMMirror construction uses the mir Data map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L259-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L259-L294

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.CMMirror.mirData_map (hc : Continuous (eqv F E))
    (hi : ∀ x : E, eqv F E (inclR (F := F) (AF F) x) = algebraMap E 𝔸[E] x) (σ : E →ₐ[F] E) (χ : Chr F E)
    (hG : (adCM σ χ).Good) (hB : BdetLaw) (hE : ExtLaw) (hP : ParLaw) [T2Space (GL ι (AE F E))]
    (two : 2 ≤ Fintype.card ι) (i₀ i₁ : ι) :
    MirData (mpp F E ι) ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) i₀ i₁ 1 1 1 ((adCM σ χ).htGL {i₀})
      (fun g => (adCM σ χ).htGL {i₁}ᶜ g - (adCM σ χ).htGL Set.univ g) ((adCM σ χ).htGL Set.univ) := by sorry
