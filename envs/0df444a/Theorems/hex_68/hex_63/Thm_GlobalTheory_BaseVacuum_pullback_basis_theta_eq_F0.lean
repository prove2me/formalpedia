-- Prove2me | Theorems.hex_68.hex_63.Thm_GlobalTheory_BaseVacuum_pullback_basis_theta_eq_F0
-- name    : GlobalTheory.BaseVacuum.pullback_basis_theta_eq_F0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:43:28.079292+00:00
-- url     : https://prove2.me/theorems/6863c633-f48d-542e-ab18-cb6b36abcee6
-- title:
--   Base Vacuum: pullback basis theta eq F0
-- statement:
--   The Base Vacuum construction uses the pullback basis theta eq F0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackBasisThetaEqF0Form.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackBasisThetaEqF0Form.lean#L11-L16

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_bf.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumLatticeBasisCoordinateEqCoordinateEquStatement
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackBasisThetaEqF0Form
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
open GlobalTheory GlobalTheory.BaseVacuum

theorem GlobalTheory.BaseVacuum.pullback_basis_theta_eq_F0 : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (n n' : ℕ) (z : TaylorLogMetric.VC D (n * 2) (n' * 2)), StandardLatticesGL3.pullB D (TaylorLogMetric.tor0 D cc δ) (bas B n n') (GL3Theta.th0 (TaylorLogMetric.lamOf D cc δ) (B.ω₀ / 2)) z = F0 B.L B.ω₀ (Ix D n n') (phi B n n' z) := by sorry
