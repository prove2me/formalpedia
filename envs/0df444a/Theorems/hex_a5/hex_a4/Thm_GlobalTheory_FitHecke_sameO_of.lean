-- Prove2me | Theorems.hex_a5.hex_a4.Thm_GlobalTheory_FitHecke_sameO_of
-- name    : GlobalTheory.FitHecke.sameO_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:24:10.20348+00:00
-- url     : https://prove2.me/theorems/a5a4014a-f491-58f5-a728-a70ce4f1f6d8
-- title:
--   Fit Hecke: same O of
-- statement:
--   The Fit Hecke construction uses the same O of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L197-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L197-L202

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

theorem GlobalTheory.FitHecke.sameO_of (T : NormalizedLocalCompatibility D M) (i i' : D.nd.Loc) (hj : D.nd.j i = D.nd.j i') (hw : D.nd.w i = D.nd.w i') :
    ∃ φ : D.nd.O i ≃+* D.nd.O i', ∀ z, iotaOC D i z = iotaOC D i' (φ z) := by sorry
