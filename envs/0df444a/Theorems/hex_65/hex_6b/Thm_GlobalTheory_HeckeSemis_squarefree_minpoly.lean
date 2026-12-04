-- Prove2me | Theorems.hex_65.hex_6b.Thm_GlobalTheory_HeckeSemis_squarefree_minpoly
-- name    : GlobalTheory.HeckeSemis.squarefree_minpoly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:24:11.206571+00:00
-- url     : https://prove2.me/theorems/656b1512-81ee-51f2-90a4-304eb5a8d05c
-- title:
--   Hecke Semis: squarefree minpoly
-- statement:
--   The Hecke Semis construction uses the squarefree minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorsOnLocalisationSpaceSemisimple.lean#L109-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorsOnLocalisationSpaceSemisimple.lean#L109-L132

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_82.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsSemisimpleOfISupEigenspace
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorsOnLocalisationSpaceSemisimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HeckeSemis
open Module
variable {U : Type} [AddCommGroup U] [Module ℂ U]
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* ℂ}

theorem GlobalTheory.HeckeSemis.squarefree_minpoly [FiniteDimensional K V] [FiniteDimensional ℂ U] (φ : V →ₛₗ[σ] U)
    (hφ : Function.Injective φ) (T : Module.End K V) (S : Module.End ℂ U) (h : ∀ x, φ (T x) = S (φ x))
    (hS : S.IsSemisimple) : Squarefree (minpoly K T) := by sorry
