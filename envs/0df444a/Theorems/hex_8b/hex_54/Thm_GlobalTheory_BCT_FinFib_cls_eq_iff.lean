-- Prove2me | Theorems.hex_8b.hex_54.Thm_GlobalTheory_BCT_FinFib_cls_eq_iff
-- name    : GlobalTheory.BCT.FinFib.cls_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:04:00.359732+00:00
-- url     : https://prove2.me/theorems/8b544a0a-6967-55fd-9c09-4a9275992d2d
-- title:
--   Fin Fib: cls eq iff
-- statement:
--   The Fin Fib construction uses the cls eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocElEventuallyMem.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocElEventuallyMem.lean#L31-L32

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_bb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSphericalUnitStatement
import Definitions.hex_f6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedClassCountCharPolyStatement
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAll
import Definitions.hex_2d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocElEventuallyMem
import Theorems.hex_c9.hex_ab.Thm_CompanionTheory_Rg_BcB_G3_FibL_cls_eq_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_83.hex_8c.Thm_GlobalTheory_SW_Base_cls_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.FinFib
variable {G : Type} [Group G]

theorem GlobalTheory.BCT.FinFib.cls_eq_iff (θ : G →* G) (x y : G) : cls θ x = cls θ y ↔ twR θ x y := by sorry
