-- Prove2me | Theorems.hex_4a.hex_6a.Thm_P2M_GlobalTheory_FitHecke_hypOutside_transport__c2eb52f8291e
-- name    : P2M_GlobalTheory_FitHecke_hypOutside_transport__c2eb52f8291e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:31:47.512849+00:00
-- url     : https://prove2.me/theorems/4a6ac530-1e0e-5fe2-9ab9-fd339929b920
-- title:
--   P2 M Global Theory Fit Hecke hyp Outside transport  c2eb52f8291e: P2 M Global Theory Fit Hecke hyp Outside transport  c2eb52f8291e
-- statement:
--   The P2 M Global Theory Fit Hecke hyp Outside transport  c2eb52f8291e construction uses the P2 M Global Theory Fit Hecke hyp Outside transport  c2eb52f8291e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L94-L98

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

theorem P2M_GlobalTheory_FitHecke_hypOutside_transport__c2eb52f8291e {μ μ' : D.what₂.Tup} {j j' : ℕ} (hμ : μ = μ') (hj : j = j')
    (a1 : 1 ≤ j) (a2 : j ≤ D.R.m) (b1 : 1 ≤ j') (b2 : j' ≤ D.R.m)
    (B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)))) :
    NG.HypOutside (M μ j a1 a2).J (M μ j a1 a2).χ B → NG.HypOutside (M μ' j' b1 b2).J (M μ' j' b1 b2).χ B := by sorry

alias «GlobalTheory».«FitHecke».«hypOutside_transport'» := P2M_GlobalTheory_FitHecke_hypOutside_transport__c2eb52f8291e
