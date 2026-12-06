-- Prove2me | Theorems.hex_ba.hex_cc.Thm_GlobalTheory_T_span_eq_ker_theta_of_distinguished_ainf
-- name    : GlobalTheory.T.span_eq_ker_theta_of_distinguished_ainf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:10:52.06864+00:00
-- url     : https://prove2.me/theorems/bacc43ee-6f67-5367-8294-13b26ce01f55
-- title:
--   T: span eq ker theta of distinguished ainf
-- statement:
--   The T construction uses the span eq ker theta of distinguished ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanEqKerThetaOfDistinguishedAinfStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanEqKerThetaOfDistinguishedAinfStatement.lean#L8-L9

import Mathlib
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanEqKerThetaOfDistinguishedAinf
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_97.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanEqKerThetaOfDistinguishedAinfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.span_eq_ker_theta_of_distinguished_ainf : ∀ (l : ℕ) [Fact l.Prime] (x : Ainf l), Per.θ l x = 0 → IsUnit ((ainfDelta l).δ x) → Ideal.span {x} = RingHom.ker (Per.θ l) := by sorry
