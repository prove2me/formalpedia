-- Prove2me | Theorems.hex_d5.hex_09.Thm_GlobalTheory_QuadKernelConj_tr_mono
-- name    : GlobalTheory.QuadKernelConj.tr_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:01:40.548219+00:00
-- url     : https://prove2.me/theorems/d5097005-2a8e-5b9d-a47f-169cf88ab0c7
-- title:
--   Quad Kernel Conj: tr mono
-- statement:
--   The Quad Kernel Conj construction uses the tr mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjOnInterQuadraticKernelsOfTraceEq.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjOnInterQuadraticKernelsOfTraceEq.lean#L22-L23

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a8.hex_ea.Def_GroundTheory_GlobalFields_Artin_LogCharpoly
import Definitions.hex_90.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjOnInterQuadraticKernelsOfTraceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory GlobalTheory.QuadKernelConj
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}

theorem GlobalTheory.QuadKernelConj.tr_mono (ρ : Γ →* GL (Fin n) k) (g : Γ) {U V : Submodule k (Fin n → k)} (h : U ≤ V) :
    tr ρ g U ≤ tr ρ g V := by sorry
