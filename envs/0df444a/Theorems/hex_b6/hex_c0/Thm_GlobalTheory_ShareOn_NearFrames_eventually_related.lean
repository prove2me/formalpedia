-- Prove2me | Theorems.hex_b6.hex_c0.Thm_GlobalTheory_ShareOn_NearFrames_eventually_related
-- name    : GlobalTheory.ShareOn.NearFrames.eventually_related
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:38:48.326722+00:00
-- url     : https://prove2.me/theorems/b6c04ba6-93a7-50ad-9ada-dc5241ef4451
-- title:
--   Near Frames: eventually related
-- statement:
--   The Near Frames construction uses the eventually related property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransporterMovesNearbyFramesOfDense.lean#L92-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransporterMovesNearbyFramesOfDense.lean#L92-L142

import Mathlib
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspOfMovesAt
import Definitions.hex_e3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransporterMovesFrameReadsInverse
import Definitions.hex_98.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
import Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolToOfOpenImmersion
import Definitions.hex_bd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameActionUpperTriangularBlockExists
import Definitions.hex_db.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransporterMovesNearbyFramesOfDense
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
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
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.NearFrames
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.ShareOn.NearFrames.eventually_related (X : Data E r) {V : Type} [TopologicalSpace V] [LocallyCompactSpace V]
    {f g : V → Frame X.Ψ r} (hf : Continuous f) (hg : Continuous g) {D S : Set V} {x : V} (hD : D ∈ nhds x)
    (hfD : ∀ z ∈ D, f z ∈ X.dom) (hgD : ∀ z ∈ D, g z ∈ X.dom) (hS : closure S ∈ nhds x)
    (h : ∀ z ∈ S, ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, g z = rmul (lact γ (f z)) b) :
    ∀ᶠ z in nhds x, ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, g z = rmul (lact γ (f z)) b := by sorry
