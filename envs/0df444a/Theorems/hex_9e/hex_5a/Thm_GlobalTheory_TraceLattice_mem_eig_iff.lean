-- Prove2me | Theorems.hex_9e.hex_5a.Thm_GlobalTheory_TraceLattice_mem_eig_iff
-- name    : GlobalTheory.TraceLattice.mem_eig_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:24:06.180848+00:00
-- url     : https://prove2.me/theorems/9e5a0f02-ce44-5dda-b963-d2b07e9068d0
-- title:
--   Trace Lattice: mem eig iff
-- statement:
--   The Trace Lattice construction uses the mem eig iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafDataOfOnTieOfIntegral.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafDataOfOnTieOfIntegral.lean#L36-L37

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K Z P : Type} [Field K] [NumberField K] [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z]
  [IsScalarTower (𝓞 K) K Z] [Group P] (ρ : Representation K P Z) (U : Subgroup P) [Fintype U] (ψ : P → 𝓞 K)
variable {ρ U ψ}

theorem GlobalTheory.TraceLattice.mem_eig_iff {y : Z} : y ∈ eig ρ U ψ ↔ ∀ u : U, ρ (u : P) y = ((ψ (u : P) : 𝓞 K) : K) • y := by sorry
