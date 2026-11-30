-- Prove2me | Theorems.hex_c0.hex_89.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_rs_rs
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.rs_rs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:46.280832+00:00
-- url     : https://prove2.me/theorems/c08927b1-b672-5d97-be20-35b4cf13a2ed
-- title:
--   Step Pf: rs rs
-- statement:
--   The Step Pf construction uses the rs rs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L44-L45

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.rs_rs {G : Shv R} {X : Scheme.{0}} {T V W : X.Opens} (h : V ≤ W) (h' : T ≤ V) (a : Sec G W.toScheme) :
    rs h' (rs h a) = rs (h'.trans h) a := by sorry
