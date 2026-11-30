-- Prove2me | Theorems.hex_84.hex_00.Thm_GlobalTheory_IndexTwoExt_isSSRep_of_ker
-- name    : GlobalTheory.IndexTwoExt.isSSRep_of_ker
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:24:53.488813+00:00
-- url     : https://prove2.me/theorems/8400de81-09a4-481a-9644-3a81d5096df9
-- title:
--   Index Two Ext: is SSRep of ker
-- statement:
--   The Index Two Ext construction uses the is SSRep of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsExtensionRepIndexTwoOfTraceInvariant.lean#L15-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsExtensionRepIndexTwoOfTraceInvariant.lean#L15-L93

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExtensionRepIndexTwoOfTraceInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IndexTwoExt
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}

theorem GlobalTheory.IndexTwoExt.isSSRep_of_ker [CharZero k] (η : Γ →* ℤˣ) (t : Γ)
    (ht : η t = -1) (ρ : Γ →* GL (Fin n) k)
    (hρ : _root_.Formalism.MainNotions.N.IsSSRep (ρ.comp η.ker.subtype)) : _root_.Formalism.MainNotions.N.IsSSRep ρ := by sorry
