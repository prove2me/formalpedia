-- Prove2me | Theorems.hex_53.hex_39.Thm_GlobalTheory_FitHecke_off_mapsTo
-- name    : GlobalTheory.FitHecke.off_mapsTo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:51:11.149839+00:00
-- url     : https://prove2.me/theorems/53393bc5-06a0-57f3-853e-e17551207eaa
-- title:
--   Fit Hecke: off maps To
-- statement:
--   The Fit Hecke construction uses the off maps To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L27-L34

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
open Formalism.L2.NCov Module Module.End
variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [IsLocalRing O] {S : Set (End K V)}

theorem GlobalTheory.FitHecke.off_mapsTo (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) (𝔪 : Ideal (Algebra.adjoin O S)) (t : Algebra.adjoin O S)
    {y : V} (hy : y ∈ off (Algebra.adjoin O S) 𝔪) : (t : End K V) y ∈ off (Algebra.adjoin O S) 𝔪 := by sorry
