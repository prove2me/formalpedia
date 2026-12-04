-- Prove2me | Theorems.hex_d8.hex_fa.Thm_GlobalTheory_SphTheta_exists_pairing_single_ne
-- name    : GlobalTheory.SphTheta.exists_pairing_single_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:40:10.561774+00:00
-- url     : https://prove2.me/theorems/d8fa0b13-224c-5658-b92d-4b3bb4c0ba35
-- title:
--   Sph Theta: exists pairing single ne
-- statement:
--   The Sph Theta construction uses the exists pairing single ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPairingSingleNe.lean#L161-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsPairingSingleNe.lean#L161-L179

import Mathlib
import Definitions.hex_ad.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SphericalThetaInertPlace
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryGl1UnitValuation
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SphTheta
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable {ϖ : L} {σ : L →+* L} {q : ℕ} {δ : L} {ψ : AddChar L ℂ} {n n' : ℕ}

theorem GlobalTheory.SphTheta.exists_pairing_single_ne (hU : IsUnramInv ϖ σ q) (h2 : Valued.v (2 : L) = 1) (hδ : Valued.v δ = 1)
    (hψ : ∃ a ∈ intL L, σ a = a ∧ ψ (ϖ⁻¹ * a) ≠ 1) (x : Matrix (Fin n') (Fin n) L) {i : Fin n'} {j : Fin n}
    (hx : x i j ∉ intL L) : ∃ u ∈ intL L, pairing σ δ ψ x (Matrix.single i.rev j.rev u) ≠ 1 := by sorry
