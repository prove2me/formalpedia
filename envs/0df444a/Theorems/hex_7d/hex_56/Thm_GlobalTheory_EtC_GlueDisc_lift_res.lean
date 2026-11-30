-- Prove2me | Theorems.hex_7d.hex_56.Thm_GlobalTheory_EtC_GlueDisc_lift_res
-- name    : GlobalTheory.EtC.GlueDisc.lift_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:13.756869+00:00
-- url     : https://prove2.me/theorems/7d565429-2894-520e-9aed-205cda9f80d2
-- title:
--   Glue Disc: lift res
-- statement:
--   The Glue Disc construction uses the lift res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIso.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIso.lean#L82-L89

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_c8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GlueDisc
variable {F : PSh} {B : Spc}

theorem GlobalTheory.EtC.GlueDisc.lift_res {k : ℕ} {V W : Scheme.{0}} (g : W ⟶ V) (z : Sx (disc.obj F ⨯ B) k V) :
    Sx.res g (lift z) = Sx.map (prod.map (sch.map g) (𝟙 B)) (lift (Sx.res g z)) := by sorry
