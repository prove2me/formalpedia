-- Prove2me | Theorems.hex_6d.hex_06.Thm_GlobalTheory_LieRead_latRank_stepLat
-- name    : GlobalTheory.LieRead.latRank_stepLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:58:39.39382+00:00
-- url     : https://prove2.me/theorems/6d06d71b-ba5b-5c6b-848f-2666f3c451c6
-- title:
--   Lie Read: lat Rank step Lat
-- statement:
--   The Lie Read construction uses the lat Rank step Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemistableLatticeRank.lean#L79-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemistableLatticeRank.lean#L79-L136

import Mathlib
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_60.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemistableLatticeRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieRead

theorem GlobalTheory.LieRead.latRank_stepLat : ∀ (D : D7) (O : Setup D) (K : Type) [Field K] [NumberField K] (F : SemiFib K),
    F.P₀.g = (letters O.S.Dw).length → Full F.lieLat → ∀ (τ : D.host.E →+* ℂ) (k : ℕ), k ≤ O.S.Dw.mult τ →
    latRank K (stepLat O F τ k) = k := by sorry
