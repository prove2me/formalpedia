-- Prove2me | Theorems.hex_9a.hex_b0.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_bd_rs
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.bd_rs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:44.460135+00:00
-- url     : https://prove2.me/theorems/9ab09558-bf74-4c03-8119-eccf556cd502
-- title:
--   Step Pf: bd rs
-- statement:
--   The Step Pf construction uses the bd rs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L86-L89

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.bd_rs {K : Cx R} {X : Scheme.{0}} {U V W : X.Opens} {n : ℤ} (h : V ≤ W) {a : Sec (K.X n) W.toScheme}
    (ha : Bd K (W.ι ⁻¹ᵁ U) n a) : Bd K (V.ι ⁻¹ᵁ U) n (rs h a) := by sorry
