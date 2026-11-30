-- Prove2me | Theorems.hex_cc.hex_fc.Thm_LateralTheory_E_DiagonalComparison_diag_aug
-- name    : LateralTheory.E.DiagonalComparison.diag_aug
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:10.88693+00:00
-- url     : https://prove2.me/theorems/ccfce2f5-caf7-5725-a75e-f0d7d824167a
-- title:
--   Diagonal Comparison: diag aug
-- statement:
--   The Diagonal Comparison construction uses the diag aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagonalComparison.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagonalComparison.lean#L27-L32

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_1c.hex_45.Def_Development_EtaleCohomology_EtaleSheaves_DiagonalComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DiagonalComparison

theorem LateralTheory.E.DiagonalComparison.diag_aug {Y X : Scheme.{0}} (f : Y ⟶ X) : diag f ≫ cechAug f = sch.map f := by sorry
