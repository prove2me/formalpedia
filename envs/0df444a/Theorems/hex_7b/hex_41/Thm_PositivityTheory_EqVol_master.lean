-- Prove2me | Theorems.hex_7b.hex_41.Thm_PositivityTheory_EqVol_master
-- name    : PositivityTheory.EqVol.master
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:54:08.94229+00:00
-- url     : https://prove2.me/theorems/7b4127a9-eab2-5ad9-a160-15aa73f76051
-- title:
--   Eq Vol: master
-- statement:
--   The Eq Vol construction uses the master property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/Master.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/Master.lean#L83-L90

import Definitions.hex_68.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexInfEqOfMemMul
import Definitions.hex_78.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexRatioCocycle
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsFundamentalDomainOfRelIndexNeZero
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.EqVol
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G]

theorem PositivityTheory.EqVol.master : ∀ (G : Type) [Group G] (S Γ : Subgroup G) (𝒦 : Set (Subgroup G)), (∀ K ∈ 𝒦, K ≤ S) → (∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ⊓ K' ∈ 𝒦) → (∀ K ∈ 𝒦, ∀ g : G, K.map (MulAut.conj g).toMonoidHom ∈ 𝒦) → (∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K.relIndex K' ≠ 0) → (∀ K ∈ 𝒦, ∀ s ∈ S, ∃ γ ∈ Γ, ∃ k ∈ K, s = γ * k) → Γ ≤ Subgroup.closure {x : G | ∀ n : ℕ, 0 < n → ∃ y : G, y ^ n = x} → (∀ g : G, ∃ n : ℕ, 0 < n ∧ ∃ z ∈ Subgroup.center G, ∃ s ∈ S, g ^ n = z * s) → ∀ K ∈ 𝒦, ∀ g : G, (K ⊓ Γ).relIndex (K.map (MulAut.conj g).toMonoidHom ⊓ Γ) = (K.map (MulAut.conj g).toMonoidHom ⊓ Γ).relIndex (K ⊓ Γ) ∧ (K ⊓ Γ).relIndex (K.map (MulAut.conj g).toMonoidHom ⊓ Γ) ≠ 0 := by sorry
