-- Prove2me | Theorems.hex_c3.hex_3b.Thm_GlobalTheory_TorusScale_ell_conj
-- name    : GlobalTheory.TorusScale.ell_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:05:31.782036+00:00
-- url     : https://prove2.me/theorems/c33b243c-b505-55ce-aac5-e6be5e8b3c4b
-- title:
--   Torus Scale: ell conj
-- statement:
--   The Torus Scale construction uses the ell conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryTorusScaleBesselCharacter.lean#L183-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryTorusScaleBesselCharacter.lean#L183-L196

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TorusScale
variable {k r : ℕ}

theorem GlobalTheory.TorusScale.ell_conj {l : ℂ} (hl : l ≠ 0) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    ell k r z (diagonal (dS k r l) * M * (diagonal (dS k r l))⁻¹) = l * ell k r z M := by sorry
