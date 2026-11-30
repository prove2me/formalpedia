-- Prove2me | Theorems.hex_5f.hex_96.Thm_GlobalTheory_GrowthOfInvariants_exists_artinRees_pow
-- name    : GlobalTheory.GrowthOfInvariants.exists_artinRees_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:49:35.842043+00:00
-- url     : https://prove2.me/theorems/5f962c23-0249-592d-b250-22127a8366dd
-- title:
--   Growth Of Invariants: exists artin Rees pow
-- statement:
--   The Growth Of Invariants construction uses the exists artin Rees pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GrowthGaloisInvariantsModPrimePowerLattice.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GrowthGaloisInvariantsModPrimePowerLattice.lean#L67-L81

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTail
import Definitions.hex_c3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetFixedMemInvariants
import Definitions.hex_c6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.GrowthOfInvariants
open Pointwise

theorem GlobalTheory.GrowthOfInvariants.exists_artinRees_pow {O M P : Type} [CommRing O] [IsNoetherianRing O] [AddCommGroup M]
    [Module O M] [AddCommGroup P] [Module O P] [Module.Finite O P] (φ : M →ₗ[O] P) (a : O) :
    ∃ c : ℕ, ∀ r, c ≤ r → ∀ x : M, φ x ∈ a ^ r • (⊤ : Submodule O P) →
      ∃ y : M, φ (x - a ^ (r - c) • y) = 0 := by sorry
