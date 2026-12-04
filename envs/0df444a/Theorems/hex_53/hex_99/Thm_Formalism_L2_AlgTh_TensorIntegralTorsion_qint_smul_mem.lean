-- Prove2me | Theorems.hex_53.hex_99.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_qint_smul_mem
-- name    : Formalism.L2.AlgTh.TensorIntegralTorsion.qint_smul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:59:48.482777+00:00
-- url     : https://prove2.me/theorems/5399223c-ceac-585c-9da2-204ff39aa8b3
-- title:
--   Tensor Integral Torsion: qint smul mem
-- statement:
--   The Tensor Integral Torsion construction uses the qint smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensZEt.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensZEt.lean#L27-L41

import Definitions.hex_6b.hex_61.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementC
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4 opU taylorMv)
open Formalism.L2.Th1.Top (IsLatH thetaZ)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.AlgTh.TensorIntegralTorsion

theorem Formalism.L2.AlgTh.TensorIntegralTorsion.qint_smul_mem {n : Type} (Λ : AddSubgroup (n → ℂ)) (b : ℤ) (d : ℕ) (hb : ∃ k : ℤ, b = 2 * k + 1)
    (hSt : ∀ x ∈ Λ, Formalism.L2.Th1.F.cmTheta b d • x ∈ Λ) (α : ℂ) (hα : IsQInt d α) (x : n → ℂ) (hx : x ∈ Λ) :
    α • x ∈ Λ := by sorry
