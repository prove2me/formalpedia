-- Prove2me | Theorems.hex_70.hex_ed.Thm_LateralTheory_E_LeafFiltPf_res_zero
-- name    : LateralTheory.E.LeafFiltPf.res_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:49:09.057579+00:00
-- url     : https://prove2.me/theorems/70ed735c-5daa-469c-88d9-0f4376f2ea86
-- title:
--   Leaf Filt Pf: res zero
-- statement:
--   The Leaf Filt Pf construction uses the res zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L17-L19

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_2f.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_LeafFiltPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafFiltPf
variable {R : Type} [CommRing R] (K : Cx R) (F : Shv R) (n : ℤ)

theorem LateralTheory.E.LeafFiltPf.res_zero (q : ℤ) (hq : q < 0) : IsZero ((res R F).X q) := by sorry
