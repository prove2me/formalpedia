-- Prove2me | Theorems.hex_61.hex_55.Thm_GlobalTheory_FitHecke_commute_gens
-- name    : GlobalTheory.FitHecke.commute_gens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:24:41.640074+00:00
-- url     : https://prove2.me/theorems/615526da-3aa8-5d4e-9123-b6a71e31b4be
-- title:
--   Fit Hecke: commute gens
-- statement:
--   The Fit Hecke construction uses the commute gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L130-L133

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

theorem GlobalTheory.FitHecke.commute_gens (T : NormalizedLocalCompatibility D M) (hstd : HeckeStd T.B) {j : ℕ} (w : D.what₂.places.Pl) (a1 : 1 ≤ j) (a2 : j ≤ D.R.m) :
    ∀ a ∈ heckeGens T.B j w, ∀ b ∈ heckeGens T.B j w, Commute a b := by sorry
