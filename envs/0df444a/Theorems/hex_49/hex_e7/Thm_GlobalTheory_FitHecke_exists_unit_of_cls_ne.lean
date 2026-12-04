-- Prove2me | Theorems.hex_49.hex_e7.Thm_GlobalTheory_FitHecke_exists_unit_of_cls_ne
-- name    : GlobalTheory.FitHecke.exists_unit_of_cls_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:47:02.565+00:00
-- url     : https://prove2.me/theorems/49e73774-eae2-5a79-891b-c2ec5f906d45
-- title:
--   Fit Hecke: exists unit of cls ne
-- statement:
--   The Fit Hecke construction uses the exists unit of cls ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L36-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L36-L58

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

theorem GlobalTheory.FitHecke.exists_unit_of_cls_ne (ψ ψ' : Algebra.adjoin O S →ₐ[O] O) (h : cls ψ ≠ cls ψ') :
    ∃ s, ∃ hs : s ∈ S, IsUnit (ψ ⟨s, Algebra.subset_adjoin hs⟩ - ψ' ⟨s, Algebra.subset_adjoin hs⟩) := by sorry
