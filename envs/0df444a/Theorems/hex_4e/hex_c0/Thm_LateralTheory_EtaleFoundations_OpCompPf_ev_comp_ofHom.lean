-- Prove2me | Theorems.hex_4e.hex_c0.Thm_LateralTheory_EtaleFoundations_OpCompPf_ev_comp_ofHom
-- name    : LateralTheory.EtaleFoundations.OpCompPf.ev_comp_ofHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:14.985355+00:00
-- url     : https://prove2.me/theorems/4ec0c35d-f400-5dda-acbb-c655ce9fe78e
-- title:
--   Op Comp Pf: ev comp of Hom
-- statement:
--   The Op Comp Pf construction uses the ev comp of Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCohomologyOperationCompOfImageSpec.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCohomologyOperationCompOfImageSpec.lean#L15-L19

import Definitions.hex_2c.hex_09.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapCompCompatible
import Definitions.hex_db.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyOperationCompOfImageSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
open LateralTheory.EtaleFoundations.OpCompPf

theorem LateralTheory.EtaleFoundations.OpCompPf.ev_comp_ofHom {R : Type} [CommRing R] {E : Spc} {I J : Cx R} {n : ℤ} (m : I ⟶ J)
    (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (α.comp (Cochain.ofHom m) (add_zero n)) p s h U x = Sec.map (m.f s) (ev α p s h U x) := by sorry
