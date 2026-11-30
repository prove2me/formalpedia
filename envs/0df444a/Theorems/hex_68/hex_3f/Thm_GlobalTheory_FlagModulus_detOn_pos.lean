-- Prove2me | Theorems.hex_68.hex_3f.Thm_GlobalTheory_FlagModulus_detOn_pos
-- name    : GlobalTheory.FlagModulus.detOn_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:20:41.466349+00:00
-- url     : https://prove2.me/theorems/683fa4fa-72d3-5243-8b69-83bf859bceef
-- title:
--   Flag Modulus: det On pos
-- statement:
--   The Flag Modulus construction uses the det On pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagNilradicalFinrankAndAbsDetConj.lean#L125-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagNilradicalFinrankAndAbsDetConj.lean#L125-L145

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {n : ℕ}

theorem GlobalTheory.FlagModulus.detOn_pos {f g : Matrix (Fin n) (Fin n) ℂ} (hgf : g * f = 1) (V : Submodule ℂ (Fin n → ℂ))
    (hV : ∀ y ∈ V, f *ᵥ y ∈ V) : 0 < detOn f V := by sorry
