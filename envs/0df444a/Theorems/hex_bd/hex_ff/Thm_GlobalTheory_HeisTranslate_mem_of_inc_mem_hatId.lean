-- Prove2me | Theorems.hex_bd.hex_ff.Thm_GlobalTheory_HeisTranslate_mem_of_inc_mem_hatId
-- name    : GlobalTheory.HeisTranslate.mem_of_inc_mem_hatId
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:38:58.290556+00:00
-- url     : https://prove2.me/theorems/bdffeba3-eafb-5219-b798-6e44f27e74a0
-- title:
--   Heis Translate: mem of inc mem hat Id
-- statement:
--   The Heis Translate construction uses the mem of inc mem hat Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergTranslateUnitVectorCongrUnimodular.lean#L19-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergTranslateUnitVectorCongrUnimodular.lean#L19-L48

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_06.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerStandardToSkewMemThetaSpace
import Definitions.hex_7a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewLStatement
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergTranslateUnitVectorCongrUnimodular
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HeisTranslate

theorem GlobalTheory.HeisTranslate.mem_of_inc_mem_hatId {D : D7} {J : Ideal (𝓞 D.host.E)} (hJ : J ≠ ⊥) {e : D.host.E}
    (he : inc D e ∈ hatId D J) : e ∈ (J : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) := by sorry
