-- Prove2me | Theorems.hex_71.hex_48.Thm_GlobalTheory_LTTilt_main
-- name    : GlobalTheory.LTTilt.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:20:47.705439+00:00
-- url     : https://prove2.me/theorems/7148d121-c0e9-5bc8-803d-cc4d23d3e00a
-- title:
--   LTTilt: main
-- statement:
--   The LTTilt construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L703-L746
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L703-L746

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_48.hex_ec.Thm_GlobalTheory_AinfK_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB
open GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per

theorem GlobalTheory.LTTilt.main : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)) (hπ : Irreducible π)
    (F : PowerSeries ↥(OL K)) (hF : IsLubinTateSeries π F) (v : ℕ → OC l),
    (∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i F) * v (n + 1) ^ i : OC l) : ℂ_[l])) (v n : ℂ_[l])) →
    v 0 = 0 → v 1 ≠ 0 →
    ∃ x : OCb l, IsTiltOf (fK K) (intToOC K π) x v ∧ x ≠ 0 ∧ ‖((x.untilt : OC l) : ℂ_[l])‖ < 1 ∧ ¬ IsUnit x ∧
      (∀ x' : OCb l, IsTiltOf (fK K) (intToOC K π) x' v → x' = x) ∧
      (∀ (G : PowerSeries ↥(OL K)) (w : ℕ → OC l),
        (∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i G) * v n ^ i : OC l) : ℂ_[l])) (w n : ℂ_[l])) →
        ∃ z : OCb l, IsTiltOf (fK K) (intToOC K π) z w ∧ (∀ z' : OCb l, IsTiltOf (fK K) (intToOC K π) z' w → z' = z) ∧
          ∀ M : ℕ, z - ∑ i ∈ Finset.range M, red K (inO K (PowerSeries.coeff i G)) * x ^ i ∈ span {x ^ M}) ∧
      ∀ (g : ↥(GK K)) (u : ↥(OL K)),
        (∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i (lubinTateHom hπ hF hF u).toPowerSeries) *
          v n ^ i : OC l) : ℂ_[l])) ((Per.σO (g : GQ l) (v n) : OC l) : ℂ_[l])) →
        ∀ M : ℕ, Per.σF (g : GQ l) x - ∑ i ∈ Finset.range M,
          red K (inO K (PowerSeries.coeff i (lubinTateHom hπ hF hF u).toPowerSeries)) * x ^ i ∈ span {x ^ M} := by sorry
