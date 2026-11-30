-- Prove2me | Theorems.hex_62.hex_86.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_van_rs
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.van_rs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:37.714859+00:00
-- url     : https://prove2.me/theorems/62864c2f-b613-5032-ac6b-bcb868df6c1d
-- title:
--   Step Pf: van rs
-- statement:
--   The Step Pf construction uses the van rs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L34-L42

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.van_rs {G : Shv R} {X : Scheme.{0}} {U V W : X.Opens} (h : V ≤ W) (b : Sec G W.toScheme)
    (hb : Sec.res (W.ι ⁻¹ᵁ U).ι b = 0) : Sec.res (V.ι ⁻¹ᵁ U).ι (rs h b) = 0 := by sorry
