-- Prove2me | Theorems.hex_6d.hex_70.Thm_PositivityTheory_EqVol_unimod
-- name    : PositivityTheory.EqVol.unimod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:08.694257+00:00
-- url     : https://prove2.me/theorems/6d70cb80-594f-5a1f-9c55-32c9911b6010
-- title:
--   Eq Vol: unimod
-- statement:
--   The Eq Vol construction uses the unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/Master.lean#L31-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/Master.lean#L31-L81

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

theorem PositivityTheory.EqVol.unimod (S Γ K : Subgroup G) (hc : ∀ g : G, K.relIndex (conjBy g K) ≠ 0 ∧ (conjBy g K).relIndex K ≠ 0)
    (hS : ∀ s ∈ S, ∃ γ ∈ Γ, ∃ k ∈ K, s = γ * k)
    (hΓ : Γ ≤ Subgroup.closure {x : G | ∀ n : ℕ, 0 < n → ∃ y : G, y ^ n = x})
    (hp : ∀ g : G, ∃ n : ℕ, 0 < n ∧ ∃ z ∈ Subgroup.center G, ∃ s ∈ S, g ^ n = z * s) (g : G) :
    K.relIndex (conjBy g K) = (conjBy g K).relIndex K := by sorry
