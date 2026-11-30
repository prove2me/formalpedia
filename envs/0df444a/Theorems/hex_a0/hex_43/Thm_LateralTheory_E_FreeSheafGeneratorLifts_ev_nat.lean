-- Prove2me | Theorems.hex_a0.hex_43.Thm_LateralTheory_E_FreeSheafGeneratorLifts_ev_nat
-- name    : LateralTheory.E.FreeSheafGeneratorLifts.ev_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:26:13.170501+00:00
-- url     : https://prove2.me/theorems/a043af1e-2196-52c9-b28d-5f380438e5b2
-- title:
--   Free Sheaf Generator Lifts: ev nat
-- statement:
--   The Free Sheaf Generator Lifts construction uses the ev nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L52-L57

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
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
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory LateralTheory.E LateralTheory.E.FreeSheafGeneratorLifts
variable {R : Type} [CommRing R]

theorem LateralTheory.E.FreeSheafGeneratorLifts.ev_nat {E : Spc} {I : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E p U) :
    ev α p s h V ((E.obj (op (SimplexCategory.mk p))).map g.op x) = Sec.res g (ev α p s h U x) := by sorry
