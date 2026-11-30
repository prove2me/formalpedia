-- Prove2me | Theorems.hex_49.hex_7d.Thm_LateralTheory_E_ChernClassEvaluation_evH_apply
-- name    : LateralTheory.E.ChernClassEvaluation.evH_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:19.98499+00:00
-- url     : https://prove2.me/theorems/497ddd73-90cc-572f-bb57-e5fea12b03db
-- title:
--   Chern Class Evaluation: ev H apply
-- statement:
--   The Chern Class Evaluation construction uses the ev H apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassEvaluation.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassEvaluation.lean#L31-L32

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

theorem LateralTheory.E.ChernClassEvaluation.evH_apply {A B : Shv R} (U : Scheme.{0}) (y : Sec A U) (f : A ⟶ B) :
    (f.hom.app (op U)).hom y = evH U y f := by sorry
