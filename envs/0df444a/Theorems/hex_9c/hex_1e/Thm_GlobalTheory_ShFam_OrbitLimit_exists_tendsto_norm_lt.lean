-- Prove2me | Theorems.hex_9c.hex_1e.Thm_GlobalTheory_ShFam_OrbitLimit_exists_tendsto_norm_lt
-- name    : GlobalTheory.ShFam.OrbitLimit.exists_tendsto_norm_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:23:47.614241+00:00
-- url     : https://prove2.me/theorems/9c1e1702-13ed-59a2-b152-43dbabf70e96
-- title:
--   Orbit Limit: exists tendsto norm lt
-- statement:
--   The Orbit Limit construction uses the exists tendsto norm lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L24-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L24-L66

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivialMonodromyOrbitConvergesSymmetricDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.BdArc Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.OrbitLimit

theorem GlobalTheory.ShFam.OrbitLimit.exists_tendsto_norm_lt {T h c : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f {w | T < w.im})
    (hp : ∀ w : ℂ, T < w.im → f (w + h) = f w) (hb : ∀ w : ℂ, T < w.im → ‖f w‖ < c) :
    ∃ L, Tendsto f imTop (𝓝 L) ∧ ‖L‖ < c := by sorry
