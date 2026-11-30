-- Prove2me | Theorems.hex_92.hex_cf.Thm_LateralTheory_E_shiftPf_shift_of
-- name    : LateralTheory.E.shiftPf.shift_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:08:30.713866+00:00
-- url     : https://prove2.me/theorems/92cf3b53-8e68-56b5-af5e-bf4002b13745
-- title:
--   shift Pf: shift of
-- statement:
--   The shift Pf construction uses the shift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/shiftPf.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/shiftPf.lean#L90-L93

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
import Definitions.hex_45.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_shiftPf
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
open LateralTheory LateralTheory.E LateralTheory.E.shiftPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.shiftPf.shift_of : LateralTheory.E.CxDescPf.shift := by sorry
