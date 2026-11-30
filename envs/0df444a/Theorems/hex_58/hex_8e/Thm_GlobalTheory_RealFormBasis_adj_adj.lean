-- Prove2me | Theorems.hex_58.hex_8e.Thm_GlobalTheory_RealFormBasis_adj_adj
-- name    : GlobalTheory.RealFormBasis.adj_adj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:34:44.384258+00:00
-- url     : https://prove2.me/theorems/588ec467-fbe0-4f8e-bed3-436307316bce
-- title:
--   Real Form Basis: adj adj
-- statement:
--   The Real Form Basis construction uses the adj adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinrankAndDetOfRealBasisSkewPart.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinrankAndDetOfRealBasisSkewPart.lean#L43-L47

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankAndDetOfRealBasisSkewPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.RealFormBasis
variable {n : ℕ} (ε : Fin n → Bool)

theorem GlobalTheory.RealFormBasis.adj_adj (X : Matrix (Fin n) (Fin n) ℂ) :
    Formalism.REAL.Jm ε * (Formalism.REAL.Jm ε * Xᴴ * Formalism.REAL.Jm ε)ᴴ * Formalism.REAL.Jm ε = X := by sorry
