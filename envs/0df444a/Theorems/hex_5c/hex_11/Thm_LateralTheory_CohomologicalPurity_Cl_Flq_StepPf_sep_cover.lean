-- Prove2me | Theorems.hex_5c.hex_11.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_sep_cover
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.sep_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:46.518947+00:00
-- url     : https://prove2.me/theorems/5c11effb-0df1-5d15-8517-4bb5ea92ceeb
-- title:
--   Step Pf: sep cover
-- statement:
--   The Step Pf construction uses the sep cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L161-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L161-L180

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.sep_cover (G : Shv R) {Y : Scheme.{0}} {A : Type} (P : A → Scheme.{0}) (f : ∀ i, P i ⟶ Y)
    [∀ i, IsOpenImmersion (f i)] (hcov : ∀ y, ∃ i, y ∈ Set.range (f i)) (s : Sec G Y)
    (hs : ∀ i, Sec.res (f i) s = 0) : s = 0 := by sorry
