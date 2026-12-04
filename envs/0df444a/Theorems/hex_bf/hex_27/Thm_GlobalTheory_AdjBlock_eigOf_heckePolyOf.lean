-- Prove2me | Theorems.hex_bf.hex_27.Thm_GlobalTheory_AdjBlock_eigOf_heckePolyOf
-- name    : GlobalTheory.AdjBlock.eigOf_heckePolyOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:46.075552+00:00
-- url     : https://prove2.me/theorems/bf27a96f-5378-5e27-b67f-3723ec5b3a8e
-- title:
--   Adj Block: eig Of hecke Poly Of
-- statement:
--   The Adj Block construction uses the eig Of hecke Poly Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapRangeAdjointLeBlockSum.lean#L135-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapRangeAdjointLeBlockSum.lean#L135-L139

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock

theorem GlobalTheory.AdjBlock.eigOf_heckePolyOf {n q : ℕ} (hq : 0 < q) (a : ℕ → ℂ) {k : ℕ} (hk : k ≤ n) :
    eigOf q (Col.heckePolyOf n q a) k = a k := by sorry
