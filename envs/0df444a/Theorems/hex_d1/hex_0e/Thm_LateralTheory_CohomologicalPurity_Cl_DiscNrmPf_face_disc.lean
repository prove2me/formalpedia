-- Prove2me | Theorems.hex_d1.hex_0e.Thm_LateralTheory_CohomologicalPurity_Cl_DiscNrmPf_face_disc
-- name    : LateralTheory.CohomologicalPurity.Cl.DiscNrmPf.face_disc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:57:00.05447+00:00
-- url     : https://prove2.me/theorems/d10e5481-5668-55d5-9219-9d4e72c6ac86
-- title:
--   Disc Nrm Pf: face disc
-- statement:
--   The Disc Nrm Pf construction uses the face disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscNrmPf.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscNrmPf.lean#L12-L13

import Definitions.hex_f1.hex_7a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscPf
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_6c.hex_bc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscNrmPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.DiscNrmPf

theorem LateralTheory.CohomologicalPurity.Cl.DiscNrmPf.face_disc {P : PSh} {U : Scheme.{0}} {p : ℕ} (x : Sx (disc.obj P) (p + 1) U) (i : Fin (p + 2)) :
    ((disc.obj P).δ i).app (op U) x = up x := by sorry
