-- Prove2me | Theorems.hex_be.hex_e6.Thm_LateralTheory_E_t_E2Cut_IL_qc
-- name    : LateralTheory.E.t_E2Cut.IL.qc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:55.699669+00:00
-- url     : https://prove2.me/theorems/bee69a13-cf48-516b-843a-3917a65fa0c5
-- title:
--   IL: qc
-- statement:
--   The IL construction uses the qc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L141-L143

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut

theorem LateralTheory.E.t_E2Cut.IL.qc {Z S : Scheme.{0}} {c : Z ⟶ S} (h : IL c) : QuasiCompact c ∧ QuasiSeparated c := by sorry
