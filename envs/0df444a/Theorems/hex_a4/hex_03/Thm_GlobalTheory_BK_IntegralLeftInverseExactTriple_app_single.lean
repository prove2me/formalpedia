-- Prove2me | Theorems.hex_a4.hex_03.Thm_GlobalTheory_BK_IntegralLeftInverseExactTriple_app_single
-- name    : GlobalTheory.BK.IntegralLeftInverseExactTriple.app_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:57:23.511528+00:00
-- url     : https://prove2.me/theorems/a40375b5-3386-45fb-a685-d4cea96a1187
-- title:
--   Integral Left Inverse Exact Triple: app single
-- statement:
--   The Integral Left Inverse Exact Triple construction uses the app single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralLeftInverseOfPhiModuleExactTriple.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralLeftInverseOfPhiModuleExactTriple.lean#L19-L25

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralLeftInverseOfPhiModuleExactTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.IntegralLeftInverseExactTriple
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.BK.IntegralLeftInverseExactTriple.app_single {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q) (τ : ZMod a)
    (u : ι → K⟦X⟧) : F.app (Pi.single τ u) = Pi.single τ (F.mat τ *ᵥ u) := by sorry
