-- Prove2me | Theorems.hex_ca.hex_91.Thm_GlobalTheory_CompanionTheory_PSubFlag_mem_Wm_iff
-- name    : GlobalTheory.CompanionTheory.PSubFlag.mem_Wm_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:59:16.597046+00:00
-- url     : https://prove2.me/theorems/ca91a999-b785-5e20-a62e-4054511aa1c6
-- title:
--   PSub Flag: mem Wm iff
-- statement:
--   The PSub Flag construction uses the mem Wm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ParabolicSubgroupEquality.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ParabolicSubgroupEquality.lean#L53-L68

import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PSubFlag
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.CompanionTheory.PSubFlag.mem_Wm_iff (hA : IsGrad ε A) (y : Fin n → ℂ) :
    y ∈ Wm A ↔ ∀ x ∈ Vm A, star x ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ y) = 0 := by sorry
