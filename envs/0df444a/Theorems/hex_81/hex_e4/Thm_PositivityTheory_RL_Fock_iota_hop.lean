-- Prove2me | Theorems.hex_81.hex_e4.Thm_PositivityTheory_RL_Fock_iota_hop
-- name    : PositivityTheory.RL.Fock.iota_hop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:20.199319+00:00
-- url     : https://prove2.me/theorems/81e4d4b7-d6d5-5f03-832b-eef510ad9412
-- title:
--   Fock: iota hop
-- statement:
--   The Fock construction uses the iota hop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L278-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLFock.lean#L278-L291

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

theorem PositivityTheory.RL.Fock.iota_hop [Fintype N] (P : W → MvPolynomial N ℂ) (c : W × N → ℂ) :
    ∑ w, iota W N (PiTensorProduct.tprod ℂ (Function.update P w (hop (fun l => c (w, l)) (P w)))) =
      hop c (iota W N (PiTensorProduct.tprod ℂ P)) := by sorry
