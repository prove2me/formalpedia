-- Prove2me | Theorems.hex_8d.hex_c8.Thm_GlobalTheory_HeightCounting_HeckeLat_mem_span_solutions
-- name    : GlobalTheory.HeightCounting.HeckeLat.mem_span_solutions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:20.742606+00:00
-- url     : https://prove2.me/theorems/8dc899f3-9d07-5327-baf3-81ed32887500
-- title:
--   Hecke Lat: mem span solutions
-- statement:
--   The Hecke Lat construction uses the mem span solutions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L105-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStableRationalLattice.lean#L105-L138

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSup
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.HeckeLat

theorem GlobalTheory.HeightCounting.HeckeLat.mem_span_solutions {R O : Type} [CommRing R] [CommRing O] [Algebra R O] [Module.Flat R O] {ι κ : Type} [Fintype ι]
    [Fintype κ] (A : ι → κ → R) (o : ι → O) (ho : ∀ k, ∑ t, o t * algebraMap R O (A t k) = 0) :
    o ∈ Submodule.span O {x : ι → O | ∃ c : ι → R, (∀ k, ∑ t, c t * A t k = 0) ∧ x = fun t => algebraMap R O (c t)} := by sorry
