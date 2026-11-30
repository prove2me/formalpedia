-- Prove2me | Theorems.hex_5d.hex_a5.Thm_GlobalTheory_LatRed_lift_of_mod
-- name    : GlobalTheory.LatRed.lift_of_mod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:26:47.859273+00:00
-- url     : https://prove2.me/theorems/5da530af-0393-5894-b61d-8088a0606486
-- title:
--   Lat Red: lift of mod
-- statement:
--   The Lat Red construction uses the lift of mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeCocyclesFinitelyGeneratedModPrime.lean#L129-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeCocyclesFinitelyGeneratedModPrime.lean#L129-L147

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_8a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2LocalStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_09.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCocyclesFinitelyGeneratedModPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.LatRed
variable {G : Type} [Group G] [TopologicalSpace G] {LL O V : Type} [Field LL] [CommRing O]
  [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}

theorem GlobalTheory.LatRed.lift_of_mod (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (hcont : ∀ x, Continuous fun g => ρ g x)
    (ϖ : O) (hϖ : algebraMap O LL ϖ ≠ 0) (d : ↥(Formalism.WeaklyAdmissibleFiltrations.latticeCocycles L)) (x : V) (hx : x ∈ L.T)
    (hd : ∀ g, ∃ u : ↥L.T, ϖ • (u : V) = (d : G → V) g - (ρ g x - x)) :
    ∃ c' : ↥(Formalism.WeaklyAdmissibleFiltrations.latticeCocycles L), ((d : G → V) - ϖ • (c' : G → V)) ∈ Formalism.WeaklyAdmissibleFiltrations.latticeCoboundaries L := by sorry
