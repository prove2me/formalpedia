-- Prove2me | Theorems.hex_c5.hex_3b.Thm_LateralTheory_E_HalfDegreeVanishing_um_hom_val
-- name    : LateralTheory.E.HalfDegreeVanishing.um_hom_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:45.448946+00:00
-- url     : https://prove2.me/theorems/c53bc16f-b6c8-5f29-b9ef-1289872f5528
-- title:
--   Half Degree Vanishing: um hom val
-- statement:
--   The Half Degree Vanishing construction uses the um hom val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing.lean#L8-L10

import Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono
import Definitions.hex_a9.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.HalfDegreeVanishing

theorem LateralTheory.E.HalfDegreeVanishing.um_hom_val {N : ℕ} {A : Type} [CommRing A] {v w v' w' : Um N A} (hv : v = v') (hw : w = w') (p : v' ⟶ w') :
    (eqToHom hv ≫ p ≫ eqToHom hw.symm).1 = p.1 := by sorry
