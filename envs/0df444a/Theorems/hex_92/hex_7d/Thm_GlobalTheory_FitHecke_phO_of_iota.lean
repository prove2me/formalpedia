-- Prove2me | Theorems.hex_92.hex_7d.Thm_GlobalTheory_FitHecke_phO_of_iota
-- name    : GlobalTheory.FitHecke.phO_of_iota
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:50:55.263986+00:00
-- url     : https://prove2.me/theorems/927d2176-59fa-599d-802e-aec566ef9a78
-- title:
--   Fit Hecke: ph O of iota
-- statement:
--   The Fit Hecke construction uses the ph O of iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L184-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L184-L195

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

theorem GlobalTheory.FitHecke.phO_of_iota (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} {i i' : D.nd.Loc} (h : i ∈ D.nd.locs j w)
    (h' : i' ∈ D.nd.locs j w) (φ : D.nd.O i ≃+* D.nd.O i') (hφ : ∀ z, iotaOC D i z = iotaOC D i' (φ z))
    (z : D.nd.O i) : T.phO j w i' h' (φ z) = T.phO j w i h z := by sorry
