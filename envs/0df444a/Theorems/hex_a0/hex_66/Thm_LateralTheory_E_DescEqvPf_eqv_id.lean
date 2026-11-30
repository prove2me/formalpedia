-- Prove2me | Theorems.hex_a0.hex_66.Thm_LateralTheory_E_DescEqvPf_eqv_id
-- name    : LateralTheory.E.DescEqvPf.eqv_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:30:02.236571+00:00
-- url     : https://prove2.me/theorems/a066d95b-14ef-5b6f-a9de-fc90b865d9ac
-- title:
--   Desc Eqv Pf: eqv id
-- statement:
--   The Desc Eqv Pf construction uses the eqv id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescEqvPf.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescEqvPf.lean#L105-L106

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_02.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafCover2Of
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Definitions.hex_82.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_DescEqvPf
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
open LateralTheory LateralTheory.E LateralTheory.E.DescEqvPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.DescEqvPf.eqv_id (E : Spc) (F : Shv R) : Eqv R (𝟙 E) F := by sorry
