-- Prove2me | Theorems.hex_a3.hex_e8.Thm_GlobalTheory_HeckeSemis_map_aeval_apply
-- name    : GlobalTheory.HeckeSemis.map_aeval_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:23:52.606838+00:00
-- url     : https://prove2.me/theorems/a3e8a81b-199b-543f-8aa5-c29ed76eb605
-- title:
--   Hecke Semis: map aeval apply
-- statement:
--   The Hecke Semis construction uses the map aeval apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorsOnLocalisationSpaceSemisimple.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorsOnLocalisationSpaceSemisimple.lean#L44-L50

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_82.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsSemisimpleOfISupEigenspace
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorsOnLocalisationSpaceSemisimple
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open GlobalTheory GlobalTheory.HeckeSemis
open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {U : Type} [AddCommGroup U] [Module ℂ U] {σ : K →+* ℂ} (φ : V →ₛₗ[σ] U) (T : Module.End K V)
  (S : Module.End ℂ U) (h : ∀ x, φ (T x) = S (φ x))
include h

theorem GlobalTheory.HeckeSemis.map_aeval_apply (p : K[X]) (x : V) : φ (aeval T p x) = aeval S (p.map σ) (φ x) := by sorry
