-- Prove2me | Theorems.hex_85.hex_2d.Thm_UpperTheory_V_Pa_Lev_UIw1_eq
-- name    : UpperTheory.V.Pa.Lev.UIw1_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:53.373713+00:00
-- url     : https://prove2.me/theorems/852d792f-8035-56d1-a60b-cb36a22581de
-- title:
--   Lev: UIw1 eq
-- statement:
--   The Lev construction uses the UIw1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/LevelModule.lean#L132-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/LevelModule.lean#L132-L132

import Definitions.hex_b5.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_Classical
import Definitions.hex_c5.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MSplitDefs
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs
import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_a7.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_LevelModule
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Pa UpperTheory.V.Pa.Lev
variable {L : Type} [Field L] [NumberField L] {n q : ℕ} {w : Fin q → Plc L} {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem UpperTheory.V.Pa.Lev.UIw1_eq (l : ℕ) : UIw1 l n w = UC n w fun _ => ellC l _ := by sorry
