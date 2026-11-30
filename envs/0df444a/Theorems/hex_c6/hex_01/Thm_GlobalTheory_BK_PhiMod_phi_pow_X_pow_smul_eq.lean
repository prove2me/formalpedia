-- Prove2me | Theorems.hex_c6.hex_01.Thm_GlobalTheory_BK_PhiMod_phi_pow_X_pow_smul_eq
-- name    : GlobalTheory.BK.PhiMod.phi_pow_X_pow_smul_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:26:13.191133+00:00
-- url     : https://prove2.me/theorems/c6012b87-9fd5-50e9-b0f6-f2150a6a3b56
-- title:
--   Phi Mod: phi pow X pow smul eq
-- statement:
--   The Phi Mod construction uses the phi pow X pow smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulDescentPhiMemLatticeOfOrbitBound.lean#L239-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulDescentPhiMemLatticeOfOrbitBound.lean#L239-L247

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
open GlobalTheory.BK.PhiMod
variable (P : PhiMod O K l e a ι)

theorem GlobalTheory.BK.PhiMod.phi_pow_X_pow_smul_eq (n k : ℕ) (v : Vec K a ι) :
    (P.phi ^ n) ((X : K⟦X⟧) ^ k • v) = (X : K⟦X⟧) ^ (k * l ^ n) • (P.phi ^ n) v := by sorry
