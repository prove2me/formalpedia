-- Prove2me | Theorems.hex_6f.hex_29.Thm_GroundTheory_Automorphic_MultiplicityOne_exists_fixedSubspace_ne_bot
-- name    : GroundTheory.Automorphic.MultiplicityOne.exists_fixedSubspace_ne_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:23:47.304795+00:00
-- url     : https://prove2.me/theorems/6f297797-e039-57c4-8d9e-6dbd72ef9521
-- title:
--   Multiplicity One: exists fixed Subspace ne bot
-- statement:
--   The Multiplicity One construction uses the exists fixed Subspace ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ArchTypeExists.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ArchTypeExists.lean#L40-L63

import Mathlib
import Definitions.hex_56.hex_e8.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FinitePart
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.MultiplicityOne.exists_fixedSubspace_ne_bot (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (hσ : σ.IsIrreducible) :
    ∃ (U : Subgroup (AdelicGLn.integralFiniteGL K n))
      (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n))),
      fixedSubspace σ (openSubgroupOf U hU : Subgroup (AdelicGLn.FiniteAdelicGL K n)) ≠ ⊥ := by sorry
