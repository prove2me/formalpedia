-- Prove2me | Theorems.hex_95.hex_5b.Thm_GlobalTheory_CartanLip_frob_unitary
-- name    : GlobalTheory.CartanLip.frob_unitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:33:25.923766+00:00
-- url     : https://prove2.me/theorems/955b493b-a89f-5398-ac5c-26c7494f5c53
-- title:
--   Cartan Lip: frob unitary
-- statement:
--   The Cartan Lip construction uses the frob unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumNormSqExpHermSubOneLeBlockMat.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumNormSqExpHermSubOneLeBlockMat.lean#L20-L28

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_be.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormSqExpHermSubOneLeBlockMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CartanLip
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CartanLip.frob_unitary (U A V : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) :
    ‖U * A * V‖ = ‖A‖ := by sorry
