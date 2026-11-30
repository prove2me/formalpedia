-- Prove2me | Theorems.hex_af.hex_7b.Thm_LateralTheory_E_FreeSheafGeneratorLifts_sub_nat
-- name    : LateralTheory.E.FreeSheafGeneratorLifts.sub_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:06.792405+00:00
-- url     : https://prove2.me/theorems/af7bef58-217e-50e8-8c00-06bdb5afbefd
-- title:
--   Free Sheaf Generator Lifts: sub nat
-- statement:
--   The Free Sheaf Generator Lifts construction uses the sub nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L59-L62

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

theorem LateralTheory.E.FreeSheafGeneratorLifts.sub_nat {E : Spc} {N : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E N U) (j l : ℕ) (h : j + l ≤ N) :
    Sx.sub ((E.obj (op (SimplexCategory.mk N))).map g.op x) j l h =
      (E.obj (op (SimplexCategory.mk l))).map g.op (Sx.sub x j l h) := by sorry
