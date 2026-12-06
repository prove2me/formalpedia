-- Prove2me | Theorems.hex_bc.hex_a8.Thm_GlobalTheory_AlphaSplit_invU_f
-- name    : GlobalTheory.AlphaSplit.invU_f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:48:10.193968+00:00
-- url     : https://prove2.me/theorems/bca808c2-f355-51a8-a2e2-14d9af12af6e
-- title:
--   Alpha Split: inv U f
-- statement:
--   The Alpha Split construction uses the inv U f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFinPartILocFEq.lean#L192-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFinPartILocFEq.lean#L192-L192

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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AlphaSplit
variable {D : D7}

theorem GlobalTheory.AlphaSplit.invU_f {N : ℕ} (χ : HeckeU D N) (x : (AE D)ˣ) : (invU χ).f x = (χ.f x)⁻¹ := by sorry
