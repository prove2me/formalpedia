-- Prove2me | Theorems.hex_66.hex_a4.Thm_GroundTheory_Global_primeIdealZetaSum_eq_mul_of_card_fiber
-- name    : GroundTheory.Global.primeIdealZetaSum_eq_mul_of_card_fiber
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:51.784485+00:00
-- url     : https://prove2.me/theorems/66a452df-f534-5147-807a-1881905ced08
-- title:
--   Global: prime Ideal Zeta Sum eq mul of card fiber
-- statement:
--   The Global construction uses the prime Ideal Zeta Sum eq mul of card fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L18-L53

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]

theorem GroundTheory.Global.primeIdealZetaSum_eq_mul_of_card_fiber {A : Set (HeightOneSpectrum (𝓞 E))}
    {T : Set (HeightOneSpectrum (𝓞 K))} (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K))
    (hπ : ∀ u ∈ A, π u ∈ T) (hN : ∀ u ∈ A, Ideal.absNorm u.asIdeal = Ideal.absNorm (π u).asIdeal)
    {n : ℕ} (hn : n ≠ 0) (hcard : ∀ v ∈ T, Nat.card {u // u ∈ A ∧ π u = v} = n) {s : ℝ}
    (hs : 1 < s) : A.primeIdealZetaSum s = n * T.primeIdealZetaSum s := by sorry
