-- Prove2me | Theorems.hex_81.hex_08.Thm_PositivityTheory_RL_Fock_iota_update
-- name    : PositivityTheory.RL.Fock.iota_update
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:46:53.038157+00:00
-- url     : https://prove2.me/theorems/81083c27-9964-5f84-b752-2e18a4bdf3a4
-- title:
--   Fock: iota update
-- statement:
--   The Fock construction uses the iota update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L243-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L243-L248

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open MvPolynomial
open scoped TensorProduct
variable (W N : Type) [Fintype W] [DecidableEq W]
variable {W N}

theorem PositivityTheory.RL.Fock.iota_update (P : W → MvPolynomial N ℂ) (w : W) (p : MvPolynomial N ℂ) :
    iota W N (PiTensorProduct.tprod ℂ (Function.update P w p)) =
      rename (Prod.mk w) p * ∏ w' ∈ Finset.univ.erase w, rename (Prod.mk w') (P w') := by sorry
