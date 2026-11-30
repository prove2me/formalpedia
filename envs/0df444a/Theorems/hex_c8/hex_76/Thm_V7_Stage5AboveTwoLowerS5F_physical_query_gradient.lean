-- Prove2me | Theorems.hex_c8.hex_76.Thm_V7_Stage5AboveTwoLowerS5F_physical_query_gradient
-- name    : V7.Stage5AboveTwoLowerS5F.physical_query_gradient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:18:03.968033+00:00
-- url     : https://prove2.me/theorems/c876a9f1-9418-4192-8417-cb018449b3e7
-- title:
--   Stage5 Above Two Lower S5 F: physical query gradient
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the physical query gradient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/LowerTheorem.lean#L9-L64
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/LowerTheorem.lean#L9-L64

import Definitions.hex_74.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5F_RateAlgebra
import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.physical_query_gradient {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d)
    (x0 : Point d) {L R rT : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hrT : 0 < rT) (hrTupper : rT < 4) {t : ℕ} (ht : t < T) :
    let normAlg := normalizedAdversaryAlgorithm x0 L R rT algorithm
    let data := unitObjectiveData p d T normAlg hT hTd
    lpNorm (conjugateExponent p)
        ((physicalOracle x0 L R rT data.completedOracle).gradient
          (physicalForward x0 R rT (data.queries t))) ≥
      L * R / (512 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p)) := by sorry
