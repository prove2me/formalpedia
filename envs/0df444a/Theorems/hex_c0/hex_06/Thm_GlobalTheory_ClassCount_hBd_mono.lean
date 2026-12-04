-- Prove2me | Theorems.hex_c0.hex_06.Thm_GlobalTheory_ClassCount_hBd_mono
-- name    : GlobalTheory.ClassCount.hBd_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:05:16.235589+00:00
-- url     : https://prove2.me/theorems/c0063a19-8835-588f-849f-c3408df90a4c
-- title:
--   Class Count: h Bd mono
-- statement:
--   The Class Count construction uses the h Bd mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HBdNonneg.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HBdNonneg.lean#L12-L20

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_43.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HBdNonneg
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.ClassCount

theorem GlobalTheory.ClassCount.hBd_mono {D : D7} {n N : ℕ} (hn : n ≤ N) (h1 : 1 ≤ 12 * (D.R.f : ℝ) ^ 2 * (N : ℝ) ^ 4 * D.host.rdE ^ 2)
    (hrd : 0 ≤ D.host.rdE) : hBd D n ≤ hBd D N := by sorry
