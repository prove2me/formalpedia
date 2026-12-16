-- Prove2me | Theorems.hex_c1.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarDepthTwist_depthSet_twist_subset
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.StarDepthTwist.depthSet_twist_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:09:12.727479+00:00
-- url     : https://prove2.me/theorems/c1aead42-76e7-58af-bdc3-6e13fe0ec4bb
-- title:
--   Star Depth Twist: depth Set twist subset
-- statement:
--   The Star Depth Twist construction uses the depth Set twist subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StarDepthTwistedGalois.lean#L53-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/StarDepthTwistedGalois.lean#L53-L78

import Mathlib
import Definitions.hex_7f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionDepthHostFixingAutInvariant
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_9a.hex_72.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthTwistedGalois
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.StarDepthTwist
variable {O : Type} [CommRing O] [Module.Finite ℤ O] {bar : O → O} {w0 : O}
variable {X : Type} [AddCommGroup X] [Module O X]
omit [Module O X]

theorem GlobalTheory.CompanionTheory.Ar.Fan.StarDepthTwist.depthSet_twist_subset (hb : CMOrd O bar) {ψ w : InvFun O} (hψ : IsTwG w0 ψ) (hw : IsTwG w0 w) (σ : O ≃+* O)
    (hσ : σ w0 = w0) (n : ℕ) (B : (Fin n → O) → (Fin n → O) → ℝ) :
    depthSet bar ψ w n (fun a b => B (fun i => σ (a i)) (fun i => σ (b i))) ⊆ depthSet bar ψ w n B := by sorry
