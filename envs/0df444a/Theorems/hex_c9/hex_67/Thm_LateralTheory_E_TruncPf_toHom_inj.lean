-- Prove2me | Theorems.hex_c9.hex_67.Thm_LateralTheory_E_TruncPf_toHom_inj
-- name    : LateralTheory.E.TruncPf.toHom_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T15:55:58.764075+00:00
-- url     : https://prove2.me/theorems/c967455e-c1a4-58cf-ae9d-dd25a83e277b
-- title:
--   Trunc Pf: to Hom inj
-- statement:
--   The Trunc Pf construction uses the to Hom inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncPf.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncPf.lean#L21-L24

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncPf
variable (R : Type) [CommRing R] (F : Shv R)

theorem LateralTheory.E.TruncPf.toHom_inj {K : Cx R} (m : ℤ) {x y : HK R K F m}
    (h : CohomologyClass.toHom x = CohomologyClass.toHom y) : x = y := by sorry
