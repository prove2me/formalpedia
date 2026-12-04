-- Prove2me | Theorems.hex_a0.hex_57.Thm_GlobalTheory_T_kerP_eq_span_beta_of_untilt_eq
-- name    : GlobalTheory.T.kerP_eq_span_beta_of_untilt_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:04:29.92852+00:00
-- url     : https://prove2.me/theorems/a057fd6e-0214-59be-a96c-313e27b02709
-- title:
--   T: ker P eq span beta of untilt eq
-- statement:
--   The T construction uses the ker P eq span beta of untilt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KerPEqSpanBetaStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KerPEqSpanBetaStatement.lean#L8-L9

import Mathlib
import Definitions.hex_dc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerPEqSpanBeta
import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_1d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerPEqSpanBetaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kerP_eq_span_beta_of_untilt_eq : ∀ (l : ℕ) [Fact l.Prime] (ϖ : Per.Fl l), ϖ.untilt = ((l : ℕ) : Per.OC l) → Per.kerP l = Ideal.span {beta ϖ} := by sorry
