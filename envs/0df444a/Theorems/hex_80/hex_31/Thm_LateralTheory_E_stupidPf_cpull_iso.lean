-- Prove2me | Theorems.hex_80.hex_31.Thm_LateralTheory_E_stupidPf_cpull_iso
-- name    : LateralTheory.E.stupidPf.cpull_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:11.383978+00:00
-- url     : https://prove2.me/theorems/8031d2a3-cf87-5854-a829-093e2413ab13
-- title:
--   stupid Pf: cpull iso
-- statement:
--   The stupid Pf construction uses the cpull iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/stupidPf.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/stupidPf.lean#L26-L30

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex LateralTheory.E.CxDescPf
open LateralTheory LateralTheory.E LateralTheory.E.stupidPf

theorem LateralTheory.E.stupidPf.cpull_iso {R : Type} [CommRing R] {K L : Cx R} (e : K ≅ L) (I : Cx R) (n : ℤ) :
    Function.Bijective (cpull e.hom I n) := by sorry
