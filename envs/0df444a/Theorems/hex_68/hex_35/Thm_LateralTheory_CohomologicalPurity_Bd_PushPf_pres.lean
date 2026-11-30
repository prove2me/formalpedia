-- Prove2me | Theorems.hex_68.hex_35.Thm_LateralTheory_CohomologicalPurity_Bd_PushPf_pres
-- name    : LateralTheory.CohomologicalPurity.Bd.PushPf.pres
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:49.155112+00:00
-- url     : https://prove2.me/theorems/683594f9-d86f-4c7e-8746-52345978024b
-- title:
--   Push Pf: pres
-- statement:
--   The Push Pf construction uses the pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/PresSheafify.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/PresSheafify.lean#L45-L54

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_e0.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_PresSheafify
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.PushPf
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.Bd.PushPf.pres (p : ℤ) : PreservesColimitsOfShape WalkingSpan (chains R ⋙ HomologicalComplex.eval _ _ p) := by sorry
