-- Prove2me | Theorems.hex_ab.hex_44.Thm_GlobalTheory_AlphaSplit_mulU_f
-- name    : GlobalTheory.AlphaSplit.mulU_f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:21.030362+00:00
-- url     : https://prove2.me/theorems/ab449845-574e-5261-8de9-51db738ab8c7
-- title:
--   Alpha Split: mul U f
-- statement:
--   The Alpha Split construction uses the mul U f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFinPartILocFEq.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFinPartILocFEq.lean#L51-L52

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_21.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFinPartILocFEq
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
noncomputable section
open GlobalTheory GlobalTheory.AlphaSplit
open Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.KDVal GlobalTheory.Mem.Col2.SplitChar
variable {D : D7}

theorem GlobalTheory.AlphaSplit.mulU_f {N₁ N₂ : ℕ} (N : ℕ) (χ₁ : HeckeU D N₁) (χ₂ : HeckeU D N₂) (hN : Even ((N₁ : ℤ) + N₂ - N)) (x : (AE D)ˣ) :
    (mulU N χ₁ χ₂ hN).f x = χ₁.f x * χ₂.f x := by sorry
