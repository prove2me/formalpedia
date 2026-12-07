-- Prove2me | Theorems.hex_b1.hex_58.Thm_GlobalTheory_UseLoc_JumpBlock_jumps_iff
-- name    : GlobalTheory.UseLoc.JumpBlock.jumps_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:52.663488+00:00
-- url     : https://prove2.me/theorems/b1589c26-4288-5a69-9a3d-245316735aff
-- title:
--   Jump Block: jumps iff
-- statement:
--   The Jump Block construction uses the jumps iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReflSBlockJIff.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReflSBlockJIff.lean#L24-L32

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_b4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReflSBlockJIff
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.JumpBlock

theorem GlobalTheory.UseLoc.JumpBlock.jumps_iff : ∀ (D : D7) (up : Bool) (j : ℕ) (ρ : D.what₂.Tau) (q : ℚ),
    q ∈ AdmissibleParameterJ.JJ D up j ρ ↔ q ∈ AdmissibleParameterJ.JW D up j ρ ∨ ∃ c : ℕ, c < D.R.t ∧ q = c := by sorry
