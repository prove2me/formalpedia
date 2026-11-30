-- Prove2me | Theorems.hex_68.hex_57.Thm_GlobalTheory_LiftLeaf_atMOfParam
-- name    : GlobalTheory.LiftLeaf.atMOfParam
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:32:25.988589+00:00
-- url     : https://prove2.me/theorems/68572c6e-7587-58ed-9e13-a9def282f486
-- title:
--   Lift Leaf: at MOf Param
-- statement:
--   The Lift Leaf construction uses the at MOf Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AtMOfParamRec.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AtMOfParamRec.lean#L20-L21

import Mathlib
import Definitions.hex_ea.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HeckeSplitOne
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AtMOfParamRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftLeaf
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem GlobalTheory.LiftLeaf.atMOfParam (D : D7) (i : D.nd.Loc) : AtMOfParam D.nd D.naut i := by sorry
