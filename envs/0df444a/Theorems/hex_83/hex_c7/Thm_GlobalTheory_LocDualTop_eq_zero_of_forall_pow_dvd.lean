-- Prove2me | Theorems.hex_83.hex_c7.Thm_GlobalTheory_LocDualTop_eq_zero_of_forall_pow_dvd
-- name    : GlobalTheory.LocDualTop.eq_zero_of_forall_pow_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:26.728778+00:00
-- url     : https://prove2.me/theorems/83c70491-18d6-4270-9fd2-95e084f54cb6
-- title:
--   Loc Dual Top: eq zero of forall pow dvd
-- statement:
--   The Loc Dual Top construction uses the eq zero of forall pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualLatticeCompactPowSmulNhdsBasis.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualLatticeCompactPowSmulNhdsBasis.lean#L12-L21

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_a5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeCompactPowSmulNhdsBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
noncomputable section
open GlobalTheory GlobalTheory.LocDualTop

theorem GlobalTheory.LocDualTop.eq_zero_of_forall_pow_dvd {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ c : O} (hϖ : Irreducible ϖ) (h : ∀ n : ℕ, ϖ ^ n ∣ c) : c = 0 := by sorry
