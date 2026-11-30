-- Prove2me | Theorems.hex_8a.hex_7b.Thm_LateralTheory_E_ChernClassEvaluation_evDelta_pf
-- name    : LateralTheory.E.ChernClassEvaluation.evDelta_pf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:15.342167+00:00
-- url     : https://prove2.me/theorems/8a7bacfa-188d-53c1-a905-c3012b471bf8
-- title:
--   Chern Class Evaluation: ev Delta pf
-- statement:
--   The Chern Class Evaluation construction uses the ev Delta pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassEvaluation.lean#L34-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassEvaluation.lean#L34-L55

import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernClassEvaluation
variable {R : Type} [CommRing R]

theorem LateralTheory.E.ChernClassEvaluation.evDelta_pf : ChernClassExistence.LeafEvDelta := by sorry
