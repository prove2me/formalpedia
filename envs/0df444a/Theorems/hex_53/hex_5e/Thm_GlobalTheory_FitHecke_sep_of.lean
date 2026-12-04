-- Prove2me | Theorems.hex_53.hex_5e.Thm_GlobalTheory_FitHecke_sep_of
-- name    : GlobalTheory.FitHecke.sep_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:24:03.124981+00:00
-- url     : https://prove2.me/theorems/535e816b-4281-5367-94ef-6a956c68748d
-- title:
--   Fit Hecke: sep of
-- statement:
--   The Fit Hecke construction uses the sep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L204-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L204-L220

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

theorem GlobalTheory.FitHecke.sep_of (T : NormalizedLocalCompatibility D M) (hstd : HeckeStd T.B) (i i' : D.nd.Loc) (φ : D.nd.O i ≃+* D.nd.O i')
    (hφ : ∀ z, iotaOC D i z = iotaOC D i' (φ z)) (hj : D.nd.j i = D.nd.j i') (hw : D.nd.w i = D.nd.w i')
    (hne : i ≠ i') (x : D.nd.X i) (x' : D.nd.X i') :
    ∃ (v : PlE D.host) (k : ℕ), SplitOut D.nd i v ∧ SplitOut D.nd i' v ∧ 1 ≤ k ∧ k ≤ D.R.nV ∧
      IsUnit (φ ((D.nd.hT i v k : D.nd.X i → D.nd.O i) x) - (D.nd.hT i' v k : D.nd.X i' → D.nd.O i') x') := by sorry
