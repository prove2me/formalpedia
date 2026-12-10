-- Prove2me | Theorems.hex_89.hex_47.Thm_GlobalTheory_ShFam_OrbitLimit_graph_limit
-- name    : GlobalTheory.ShFam.OrbitLimit.graph_limit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:47:38.11669+00:00
-- url     : https://prove2.me/theorems/8947935b-2d02-5ff9-bd4a-d23228d0800d
-- title:
--   Orbit Limit: graph limit
-- statement:
--   The Orbit Limit construction uses the graph limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L152-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L152-L179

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

theorem GlobalTheory.ShFam.OrbitLimit.graph_limit {N p : ℕ} (hp : p ≤ N) {T h : ℝ} (hh : 0 < h) {Y : ℂ → Matrix (Fin N) (Fin p) ℂ}
    (hd : ∀ a j, DifferentiableOn ℂ (fun w => Y w a j) {w | T < w.im})
    (hper : ∀ w : ℂ, T < w.im → Y (w + h) = Y w) (hG : ∀ w : ℂ, T < w.im → IsGraph hp (Y w)) :
    ∃ Y₀, IsGraph hp Y₀ ∧ ∀ a j, Tendsto (fun w => Y w a j) imTop (𝓝 (Y₀ a j)) := by sorry
