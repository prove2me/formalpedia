-- Prove2me | Theorems.hex_91.hex_eb.Thm_GlobalTheory_HenQ_DetDParts_foldr_pdL_eq
-- name    : GlobalTheory.HenQ.DetDParts.foldr_pdL_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:35:17.735142+00:00
-- url     : https://prove2.me/theorems/91ebc62c-7df6-429a-9744-72886d847eea
-- title:
--   Det DParts: foldr pd L eq
-- statement:
--   The Det DParts construction uses the foldr pd L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDIsTestAndIntegralParts.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDIsTestAndIntegralParts.lean#L79-L86

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDIsTestAndIntegralParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Polynomial GroundTheory.Automorphic UpperTheory.V
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf toL rmul invSet CuspSub)
open scoped ContDiff
open GlobalTheory.HenQ
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.DetDParts
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.HenQ.DetDParts.foldr_pdL_eq (v : InfinitePlace K) (p : Equiv.Perm (Fin n)) (F : Lie K n → ℂ) (l : List (Fin n)) :
    l.foldr (fun j G => pdL v (p j) j G) F = wD (wordOf v p l) F := by sorry
