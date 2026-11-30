-- Prove2me | Theorems.hex_74.hex_18.Thm_LateralTheory_E_L_sec_gluePf_typeSheaf
-- name    : LateralTheory.E.L_sec_gluePf.typeSheaf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:03.680878+00:00
-- url     : https://prove2.me/theorems/7418fb50-5b27-5f45-b950-5e2559a75b0b
-- title:
--   L sec glue Pf: type Sheaf
-- statement:
--   The L sec glue Pf construction uses the type Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LSecGluePf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LSecGluePf.lean#L8-L10

import Definitions.hex_ed.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPf
import Definitions.hex_46.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LSecGluePf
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
open LateralTheory LateralTheory.E LateralTheory.E.L_sec_gluePf

theorem LateralTheory.E.L_sec_gluePf.typeSheaf {R : Type} [CommRing R] (F : Shv R) :
    Presieve.IsSheaf Scheme.etaleTopology (F.obj ⋙ forget (ModuleCat.{1} (ULift.{1} R))) := by sorry
