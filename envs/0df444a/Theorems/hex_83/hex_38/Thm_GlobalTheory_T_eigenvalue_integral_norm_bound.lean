-- Prove2me | Theorems.hex_83.hex_38.Thm_GlobalTheory_T_eigenvalue_integral_norm_bound
-- name    : GlobalTheory.T.eigenvalue_integral_norm_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:09.241133+00:00
-- url     : https://prove2.me/theorems/8338b843-514a-5a8a-b928-7eb316a11d6f
-- title:
--   T: eigenvalue integral norm bound
-- statement:
--   The T construction uses the eigenvalue integral norm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvalueIntegralNormBound.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvalueIntegralNormBound.lean#L9-L10

import Mathlib
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorMapEigenvalueNormBound
import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_46.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtP
import Definitions.hex_94.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueIntegralNormBound
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eigenvalue_integral_norm_bound : ∀ (p : ℕ) [Fact p.Prime] (Kw : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r : ℕ) (N : Matrix (Fin n) (Fin n) Kw) (H k : GL (Fin n) (KQ p Kw r)), k ∈ Kres p Kw n r → N.map (inclK p Kw r) = ((H * k * H⁻¹ : GL (Fin n) (KQ p Kw r)) : Matrix (Fin n) (Fin n) (KQ p Kw r)) → ∀ (v : Fin n → PadicAlgCl p) (c : PadicAlgCl p), v ≠ 0 → N.map (fun x => (x : PadicAlgCl p)) *ᵥ v = c • v → ‖c‖ ≤ 1 := by sorry
