-- Prove2me | Theorems.hex_a2.hex_22.Thm_GroundTheory_Arith_SchemeCoh_qcoh_exists_res_eq_of_qcqs
-- name    : GroundTheory.Arith.SchemeCoh.qcoh_exists_res_eq_of_qcqs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:45:37.480592+00:00
-- url     : https://prove2.me/theorems/a2220b2d-ff9d-4a9d-b465-7ad83049b94d
-- title:
--   Scheme Coh: qcoh exists res eq of qcqs
-- statement:
--   The Scheme Coh construction uses the qcoh exists res eq of qcqs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/QcqsPushforward.lean#L54-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/QcqsPushforward.lean#L54-L124

import Mathlib
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {Y : Scheme.{u}} (G : Y.Modules)
variable [G.IsQuasicoherent]

theorem GroundTheory.Arith.SchemeCoh.qcoh_exists_res_eq_of_qcqs {U : Y.Opens} (hU : IsCompact (U : Set Y))
    (hU' : IsQuasiSeparated (U : Set Y)) (h : Γ(Y, U)) (m : Γ(G, Y.basicOpen h)) :
    ∃ (e : ℕ) (m' : Γ(G, U)), resF G (Y.basicOpen_le h) m' = resO (Y.basicOpen_le h) h ^ e • m := by sorry
