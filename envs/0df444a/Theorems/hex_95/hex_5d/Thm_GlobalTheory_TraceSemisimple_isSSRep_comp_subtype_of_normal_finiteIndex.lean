-- Prove2me | Theorems.hex_95.hex_5d.Thm_GlobalTheory_TraceSemisimple_isSSRep_comp_subtype_of_normal_finiteIndex
-- name    : GlobalTheory.TraceSemisimple.isSSRep_comp_subtype_of_normal_finiteIndex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:09:20.480133+00:00
-- url     : https://prove2.me/theorems/955dd17a-e7c5-5705-a801-c08a469a419d
-- title:
--   Trace Semisimple: is SSRep comp subtype of normal finite Index
-- statement:
--   The Trace Semisimple construction uses the is SSRep comp subtype of normal finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleRestrictNormalFiniteIndex.lean#L10-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleRestrictNormalFiniteIndex.lean#L10-L101

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_21.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniNilp
import Definitions.hex_9e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerate
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceNondegenerateOfIsSSRep
import Definitions.hex_d4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleRestrictNormalFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory GlobalTheory.TraceSemisimple

theorem GlobalTheory.TraceSemisimple.isSSRep_comp_subtype_of_normal_finiteIndex :
    ∀ (Γ k : Type) [Group Γ] [Field k] [CharZero k] (a : ℕ) (ρ : Γ →* GL (Fin a) k)
      (N : Subgroup Γ), N.Normal → N.FiniteIndex → IsSSRep ρ → IsSSRep (ρ.comp N.subtype) := by sorry
