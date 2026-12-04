-- Prove2me | Theorems.hex_76.hex_a2.Thm_GlobalTheory_T_exists_theta_kernel_eq_filtration_one
-- name    : GlobalTheory.T.exists_theta_kernel_eq_filtration_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:39:29.430973+00:00
-- url     : https://prove2.me/theorems/76a2ba0c-b91e-475b-a1dd-bf9e3ddfa6d8
-- title:
--   T: exists theta kernel eq filtration one
-- statement:
--   The T construction uses the exists theta kernel eq filtration one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsThetaKernelEqFiltrationOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsThetaKernelEqFiltrationOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_70.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaKernelEqFiltrationOne
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_d7.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaKernelEqFiltrationOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_theta_kernel_eq_filtration_one : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ), ∃ θ : A.Acr n →+* A.Un n, (∀ x : A.W, θ (A.toAcr n x) = Ideal.Quotient.mk _ (A.th x)) ∧ RingHom.ker θ = A.Fil n 1 := by sorry
