-- Prove2me | Theorems.hex_4b.hex_70.Thm_GlobalTheory_PointOfFrames_exists_frame_mulVec
-- name    : GlobalTheory.PointOfFrames.exists_frame_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:40:08.154852+00:00
-- url     : https://prove2.me/theorems/4b700740-ba85-5fb6-aaef-ef9c2860471c
-- title:
--   Point Of Frames: exists frame mul Vec
-- statement:
--   The Point Of Frames construction uses the exists frame mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtOfFrameEqOfPointEq.lean#L136-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtOfFrameEqOfPointEq.lean#L136-L220

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_4f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsInverseBlock
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmTypeLetterFrameColumnDictionary
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_92.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfC
import Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtOfFrameEqOfPointEq
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexOrder
open GlobalTheory GlobalTheory.PointOfFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.PointOfFrames.exists_frame_mulVec (X : Data E r) {p : ℕ} (hr : r = p + X.p0) (ρ : (E →+* ℂ) → (E →+* ℂ))
    (hρ : Function.Bijective ρ) (m : (E →+* ℂ) → ℕ) (hp : ∀ τ, ρ τ ∈ X.Ψ → m τ = p)
    (hq : ∀ τ, ρ τ ∉ X.Ψ → m τ = X.p0) {g : ℕ} (e : Fin g ≃ Σ τ, Fin (m τ)) (V : Matrix (Fin g) (Fin g) ℂ)
    (hV : IsUnit V.det) (hVt : ∀ j j', V j j' ≠ 0 → (e j).1 = (e j').1) (x : Frame X.Ψ r) :
    ∃ b : Frame X.Ψ r, (∀ τ, (mat b τ).det ≠ 0) ∧
      (∀ τ (a c : Fin r), (c : ℕ) < X.p0 → ¬ (a : ℕ) < X.p0 → b τ a c = 0) ∧
      ∀ v j, perFr X (rmul x b) v (ρ (e j).1) (e j).2 = (V *ᵥ fun j => perFr X x v (ρ (e j).1) (e j).2) j := by sorry
