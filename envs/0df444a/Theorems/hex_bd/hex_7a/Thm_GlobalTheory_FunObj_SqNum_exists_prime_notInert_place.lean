-- Prove2me | Theorems.hex_bd.hex_7a.Thm_GlobalTheory_FunObj_SqNum_exists_prime_notInert_place
-- name    : GlobalTheory.FunObj.SqNum.exists_prime_notInert_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:56:09.965769+00:00
-- url     : https://prove2.me/theorems/bd7a8db2-6b82-5eeb-999c-5bcbde5e70a3
-- title:
--   Sq Num: exists prime not Inert place
-- statement:
--   The Sq Num construction uses the exists prime not Inert place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeNotInertPlaceOfMem.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeNotInertPlaceOfMem.lean#L22-L52

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_e3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNotInertPlaceOfMem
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
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum

theorem GlobalTheory.FunObj.SqNum.exists_prime_notInert_place : ∀ {D : D7} {T : Type} {L : LevCh D T} (P : Places L) (v : HeightOneSpectrum (𝓞 D.host.F)),
    v ∈ P.S0 → ∃ q : ℕ, q.Prime ∧ ¬ InertQ D q ∧ ((q : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal := by sorry
