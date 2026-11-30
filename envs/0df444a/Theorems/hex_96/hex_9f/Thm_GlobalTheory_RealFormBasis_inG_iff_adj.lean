-- Prove2me | Theorems.hex_96.hex_9f.Thm_GlobalTheory_RealFormBasis_inG_iff_adj
-- name    : GlobalTheory.RealFormBasis.inG_iff_adj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:28:28.06161+00:00
-- url     : https://prove2.me/theorems/969f6f55-a138-5aad-b1fa-166adf31dcde
-- title:
--   Real Form Basis: in G iff adj
-- statement:
--   The Real Form Basis construction uses the in G iff adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinrankAndDetOfRealBasisSkewPart.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinrankAndDetOfRealBasisSkewPart.lean#L28-L41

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

theorem GlobalTheory.RealFormBasis.inG_iff_adj (X : Matrix (Fin n) (Fin n) ℂ) :
    Formalism.REAL.inG ε X ↔ Formalism.REAL.Jm ε * Xᴴ * Formalism.REAL.Jm ε = -X := by sorry
