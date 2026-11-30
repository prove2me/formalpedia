-- Prove2me | Theorems.hex_80.hex_46.Thm_GlobalTheory_GramExp_blockM_mul
-- name    : GlobalTheory.GramExp.blockM_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:50:56.32683+00:00
-- url     : https://prove2.me/theorems/8046b185-0457-5b8c-b72c-51498fbe761c
-- title:
--   Gram Exp: block M mul
-- statement:
--   The Gram Exp construction uses the block M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetImageBall.lean#L212-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetImageBall.lean#L212-L216

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetImageBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SnMass
open scoped ENNReal
open GlobalTheory GlobalTheory.GramExp

theorem GlobalTheory.GramExp.blockM_mul {a b : ℕ} (P P' : Matrix (Fin a) (Fin a) ℂ) (Q Q' : Matrix (Fin a) (Fin b) ℂ)
    (R R' : Matrix (Fin b) (Fin a) ℂ) (S S' : Matrix (Fin b) (Fin b) ℂ) :
    blockM P Q R S * blockM P' Q' R' S' =
      blockM (P * P' + Q * R') (P * Q' + Q * S') (R * P' + S * R') (R * Q' + S * S') := by sorry
