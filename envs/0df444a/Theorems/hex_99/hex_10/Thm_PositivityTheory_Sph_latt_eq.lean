-- Prove2me | Theorems.hex_99.hex_10.Thm_PositivityTheory_Sph_latt_eq
-- name    : PositivityTheory.Sph.latt_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T09:04:18.306412+00:00
-- url     : https://prove2.me/theorems/99105a12-2579-4695-b54d-ab88441a57e1
-- title:
--   Sph: latt eq
-- statement:
--   The Sph construction uses the latt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/LattEq.lean#L11-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/LattEq.lean#L11-L78

import Definitions.hex_d2.hex_35.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LatDefs
import Definitions.hex_35.hex_69.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LattEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Sph.latt_eq {n d : ℕ} {t : k} (ht : t ≠ 0) (Y₀ : Matrix (Fin n) (Fin d) k) :
    ∃ h : GL (Fin d) k, ∀ v : Fin d → k, v ∈ latt t Y₀ ↔ ∀ j, (v ᵥ* h.1) j ∈ 𝒪[k] := by sorry
