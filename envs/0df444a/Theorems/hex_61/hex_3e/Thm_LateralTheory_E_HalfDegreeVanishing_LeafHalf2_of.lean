-- Prove2me | Theorems.hex_61.hex_3e.Thm_LateralTheory_E_HalfDegreeVanishing_LeafHalf2_of
-- name    : LateralTheory.E.HalfDegreeVanishing.LeafHalf2_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:46.027064+00:00
-- url     : https://prove2.me/theorems/613e0fbc-947d-49f4-8ee6-da9d632a3302
-- title:
--   Half Degree Vanishing: Leaf Half2 of
-- statement:
--   The Half Degree Vanishing construction uses the Leaf Half2 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L140-L147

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

theorem LateralTheory.E.HalfDegreeVanishing.LeafHalf2_of (hM : LeafMapW) : LeafHalf2 := by sorry
