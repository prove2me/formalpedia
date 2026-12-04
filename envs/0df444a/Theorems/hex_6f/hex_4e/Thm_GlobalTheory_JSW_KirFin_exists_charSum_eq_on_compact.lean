-- Prove2me | Theorems.hex_6f.hex_4e.Thm_GlobalTheory_JSW_KirFin_exists_charSum_eq_on_compact
-- name    : GlobalTheory.JSW.KirFin.exists_charSum_eq_on_compact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:41.138738+00:00
-- url     : https://prove2.me/theorems/6f4e8efa-0c0a-5c16-8781-ef7efaaa5f5f
-- title:
--   Kir Fin: exists char Sum eq on compact
-- statement:
--   The Kir Fin construction uses the exists char Sum eq on compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteCharacterSumEqLocallyConstantOnCompa.lean#L9-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteCharacterSumEqLocallyConstantOnCompa.lean#L9-L76

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_9d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCharacterSumEqLocallyConstantOnCompa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirFin

theorem GlobalTheory.JSW.KirFin.exists_charSum_eq_on_compact : ∀ {F : Type} [NormedField F] (ψ : AddChar F ℂ), IsLocallyConstant ψ → ψ ≠ 1 →
    ∀ {ι : Type} [Fintype ι] (K : Set (ι → F)), IsCompact K → ∀ Φ : (ι → F) → ℂ, IsLocallyConstant Φ →
    ∃ T : (ι → F) →₀ ℂ, ∀ r ∈ K, (T.sum fun v c => c * ψ (r ⬝ᵥ v)) = Φ r := by sorry
