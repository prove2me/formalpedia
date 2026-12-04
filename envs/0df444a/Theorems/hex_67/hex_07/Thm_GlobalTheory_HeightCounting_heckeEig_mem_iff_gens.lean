-- Prove2me | Theorems.hex_67.hex_07.Thm_GlobalTheory_HeightCounting_heckeEig_mem_iff_gens
-- name    : GlobalTheory.HeightCounting.heckeEig_mem_iff_gens
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:21.677786+00:00
-- url     : https://prove2.me/theorems/6707d15b-8687-5a08-baae-4927d14a5d8a
-- title:
--   Height Counting: hecke Eig mem iff gens
-- statement:
--   The Height Counting construction uses the hecke Eig mem iff gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeMultiplicityEqFinrankJointEigenspace.lean#L15-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeMultiplicityEqFinrankJointEigenspace.lean#L15-L59

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_e7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeMultiplicityEqFinrankJointEigenspace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  NumberField IsDedekindDomain Polynomial Module Module.End
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}

theorem GlobalTheory.HeightCounting.heckeEig_mem_iff_gens (N : NData R H what₂) (i : N.Loc) (x : N.X i)
    (y : TensorProduct (N.O i) (FractionRing (N.O i)) (N.Mt i)) :
    y ∈ heckeEig (N.T i) (N.act i) x ↔ ∀ v k, SplitOut N i v → 1 ≤ k → k ≤ R.nV →
      ((N.act i (N.hT i v k)).baseChange (FractionRing (N.O i))) y =
        algebraMap (N.O i) (FractionRing (N.O i)) ((N.hT i v k : N.X i → N.O i) x) • y := by sorry
