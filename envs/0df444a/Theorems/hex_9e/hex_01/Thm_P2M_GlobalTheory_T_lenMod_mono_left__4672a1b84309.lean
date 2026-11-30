-- Prove2me | Theorems.hex_9e.hex_01.Thm_P2M_GlobalTheory_T_lenMod_mono_left__4672a1b84309
-- name    : P2M_GlobalTheory_T_lenMod_mono_left__4672a1b84309
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:48:08.278765+00:00
-- url     : https://prove2.me/theorems/9e01dd93-473a-562d-89bb-0fd84d953ca6
-- title:
--   P2 M Global Theory T len Mod mono left  4672a1b84309: P2 M Global Theory T len Mod mono left  4672a1b84309
-- statement:
--   The P2 M Global Theory T len Mod mono left  4672a1b84309 construction uses the P2 M Global Theory T len Mod mono left  4672a1b84309 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LenModMonoLeftStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LenModMonoLeftStatement.lean#L8-L9

import Mathlib
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModMonoLeft
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_c2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModMonoLeftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_lenMod_mono_left__4672a1b84309 : ∀ {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (S S' H : Submodule O M), S ≤ S' → BlochKatoDuality.lenMod S H ≤ BlochKatoDuality.lenMod S' H := by sorry

alias «GlobalTheory».«T».«lenMod_mono_left'» := P2M_GlobalTheory_T_lenMod_mono_left__4672a1b84309
