-- Prove2me | Theorems.hex_89.hex_12.Thm_GlobalTheory_StableExt_isSSRep_of_finite
-- name    : GlobalTheory.StableExt.isSSRep_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:34:34.473593+00:00
-- url     : https://prove2.me/theorems/89126b8b-5a79-4c51-b28a-319d556a0707
-- title:
--   Stable Ext: is SSRep of finite
-- statement:
--   The Stable Ext construction uses the is SSRep of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemidirectCharacterExtOfStable.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemidirectCharacterExtOfStable.lean#L14-L23

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_9f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_MatrixTraceIffIsCharacterOverSubfieldComplex
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_56.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSSRepOfFiniteIndex
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyPowMulEqOneStatement
import Definitions.hex_ed.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemidirectCharacterExtOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.StableExt

theorem GlobalTheory.StableExt.isSSRep_of_finite {G : Type} [Group G] [Finite G] {d : ℕ} (ρ : G →* GL (Fin d) ℂ) :
    Formalism.MainNotions.N.IsSSRep ρ := by sorry
