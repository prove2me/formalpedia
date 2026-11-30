-- Prove2me | Theorems.hex_4f.hex_20.Thm_LateralTheory_E_HalfDegreeVanishing_wb_mulVec
-- name    : LateralTheory.E.HalfDegreeVanishing.wb_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:28.483713+00:00
-- url     : https://prove2.me/theorems/4f20a01e-4089-5989-afd3-a988ae0288ab
-- title:
--   Half Degree Vanishing: wb mul Vec
-- statement:
--   The Half Degree Vanishing construction uses the wb mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L31-L37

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

theorem LateralTheory.E.HalfDegreeVanishing.wb_mulVec {A : Type} [CommRing A] (g : GL (Fin a) A) (h : GL (Fin b) A) (v : Fin (a + b) → A) :
    wb (a := a) ((blockGL a b A g h).val.mulVec v) = h.val.mulVec (wb (a := a) v) := by sorry
