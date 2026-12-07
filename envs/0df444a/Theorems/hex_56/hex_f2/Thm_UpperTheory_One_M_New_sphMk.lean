-- Prove2me | Theorems.hex_56.hex_f2.Thm_UpperTheory_One_M_New_sphMk
-- name    : UpperTheory.One.M.New.sphMk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:07.158998+00:00
-- url     : https://prove2.me/theorems/56f23f2b-fe2e-58e3-93f2-bcde073091ec
-- title:
--   New: sph Mk
-- statement:
--   The New construction uses the sph Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/GoodAUIso.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/GoodAUIso.lean#L49-L49

import Definitions.hex_65.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SwOn
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_43.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicSideEmptyLocal
import Definitions.hex_9d.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_GoodAUIso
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain
open UpperTheory.Zero.LLC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.One UpperTheory.One.M
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open UpperTheory.One.M.New

theorem UpperTheory.One.M.New.sphMk {π : NG.AutRep L n} {v} (h : Sph0 π v) (hg : NoSplit L v → GoodAU π) : SphAtG π v := by sorry
