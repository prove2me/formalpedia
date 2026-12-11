-- Prove2me | Theorems.hex_c5.hex_73.Thm_GlobalTheory_T_dual_weyl_invariant_pairing
-- name    : GlobalTheory.T.dual_weyl_invariant_pairing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:02:27.642387+00:00
-- url     : https://prove2.me/theorems/c57317b2-7315-54a2-8804-c3d028c058fa
-- title:
--   T: dual weyl invariant pairing
-- statement:
--   The T construction uses the dual weyl invariant pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylInvariantPairingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylInvariantPairingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_db.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylInvariantPairing
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_ed.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylInvariantPairingStatement
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_f4.hex_fd.Thm_GlobalTheory_HasLogGrowthEntries_transpose
import Theorems.hex_f4.hex_34.Thm_GlobalTheory_IsLogBounded_transpose
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dual_weyl_invariant_pairing : ∀ (n : ℕ) (ν : Fin n → ℕ), ∃ b : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] ℂ, (∀ u ∈ Formalism.GradedWeylDivisibility.dualWeyl ℂ n n ν, u ≠ 0 → ∃ v ∈ Formalism.GradedWeylDivisibility.dualWeyl ℂ n n ν, b v u ≠ 0) ∧ ∀ (g : GL (Fin n) ℂ) v u, b (Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (g : Matrix (Fin n) (Fin n) ℂ).transpose v) (Formalism.UG.dwAct ℂ n n g u) = b v u := by sorry
