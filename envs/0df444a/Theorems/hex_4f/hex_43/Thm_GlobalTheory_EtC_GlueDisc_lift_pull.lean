-- Prove2me | Theorems.hex_4f.hex_43.Thm_GlobalTheory_EtC_GlueDisc_lift_pull
-- name    : GlobalTheory.EtC.GlueDisc.lift_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:15.079967+00:00
-- url     : https://prove2.me/theorems/4f4346f2-5b6b-5d20-be00-67a5c25de9bc
-- title:
--   Glue Disc: lift pull
-- statement:
--   The Glue Disc construction uses the lift pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIso.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIso.lean#L97-L105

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

theorem GlobalTheory.EtC.GlueDisc.lift_pull {k : ℕ} {U W : Scheme.{0}} (x : F.obj (op U)) (y : Sx (sch.obj U ⨯ B) k W) :
    Sx.map (prod.map (sch.map (Sx.map prod.fst y : W ⟶ U)) (𝟙 B))
      (lift (Sx.map (E := sch.obj U ⨯ B) (prod.map (disc.map (yonedaEquiv.symm x)) (𝟙 B)) y)) = y := by sorry
