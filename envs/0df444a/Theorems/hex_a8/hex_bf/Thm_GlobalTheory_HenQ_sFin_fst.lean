-- Prove2me | Theorems.hex_a8.hex_bf.Thm_GlobalTheory_HenQ_sFin_fst
-- name    : GlobalTheory.HenQ.sFin_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:35:09.366103+00:00
-- url     : https://prove2.me/theorems/a8bf376b-d7b1-5a18-9a79-0b647adb0528
-- title:
--   Hen Q: s Fin fst
-- statement:
--   The Hen Q construction uses the s Fin fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightFinGLLeInvAbsDet.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightFinGLLeInvAbsDet.lean#L22-L22

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_47.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFinGLLeInvAbsDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HenQ
open GlobalTheory.CuspRep (GA Af finGL)
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory GlobalTheory.HenQ
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.HenQ.sFin_fst (x : Af K) : (GlobalTheory.CuspRep.sFin K x).1 = 0 := by sorry
