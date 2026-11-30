-- Prove2me | Theorems.hex_73.hex_89.Thm_LateralTheory_E_HalfDegreeVanishing_allSec_of
-- name    : LateralTheory.E.HalfDegreeVanishing.allSec_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:19.898971+00:00
-- url     : https://prove2.me/theorems/7389c1c7-8d90-5305-abe7-c5986847e3ef
-- title:
--   Half Degree Vanishing: all Sec of
-- statement:
--   The Half Degree Vanishing construction uses the all Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L50-L63

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono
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
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))

theorem LateralTheory.E.HalfDegreeVanishing.allSec_of {n : ℕ} {X : Scheme.{0}} (x : Sx (PB (bsumOf V W)) n X) (h : Second V W x) : AllSec V W x := by sorry
