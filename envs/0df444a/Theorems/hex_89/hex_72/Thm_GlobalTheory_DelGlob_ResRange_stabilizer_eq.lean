-- Prove2me | Theorems.hex_89.hex_72.Thm_GlobalTheory_DelGlob_ResRange_stabilizer_eq
-- name    : GlobalTheory.DelGlob.ResRange.stabilizer_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:55.845639+00:00
-- url     : https://prove2.me/theorems/8972a5eb-d8c2-58ea-b852-b29a7e3b4a01
-- title:
--   Res Range: stabilizer eq
-- statement:
--   The Res Range construction uses the stabilizer eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResGRangeSpec.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResGRangeSpec.lean#L40-L52

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_02.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResGRangeSpec
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob GlobalTheory.DelGlob.ResRange
variable (Ω K L : Type) [Field Ω] [Field K] [Algebra K Ω] [Field L] [Algebra L Ω] [Algebra K L]
  [IsScalarTower K L Ω]
attribute [local instance] embAction

theorem GlobalTheory.DelGlob.ResRange.stabilizer_eq :
    MulAction.stabilizer (G K Ω) (IsScalarTower.toAlgHom K L Ω) =
      (resG K L Ω).range := by sorry
