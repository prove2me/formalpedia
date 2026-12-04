-- Prove2me | Theorems.hex_b9.hex_ef.Thm_GlobalTheory_FitHecke_hypOutside_mono
-- name    : GlobalTheory.FitHecke.hypOutside_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:24:09.789682+00:00
-- url     : https://prove2.me/theorems/b9efed7f-0d1b-5290-b3c5-3e92a1ee9d02
-- title:
--   Fit Hecke: hyp Outside mono
-- statement:
--   The Fit Hecke construction uses the hyp Outside mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L242-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L242-L251

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}

theorem GlobalTheory.FitHecke.hypOutside_mono (J : Subgroup (GAf D.host.E D.R.nV)) (χ : J →* ℂˣ)
    {B B' : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)))} (hB : B ⊆ B') (h : NG.HypOutside J χ B) :
    NG.HypOutside J χ B' := by sorry
