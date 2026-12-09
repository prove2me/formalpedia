-- Prove2me | Theorems.hex_a4.hex_2b.Thm_GlobalTheory_FrameLog_keeps_par
-- name    : GlobalTheory.FrameLog.keeps_par
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:39:46.388907+00:00
-- url     : https://prove2.me/theorems/a42b62d8-2c74-583a-9c28-2852a3eec396
-- title:
--   Frame Log: keeps par
-- statement:
--   The Frame Log construction uses the keeps par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L165-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L165-L214

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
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
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
open scoped Matrix.Norms.Elementwise
variable {p : ℕ} {Ω : Set (Matrix (Fin N) (Fin N) ℂ)} {f : Matrix (Fin N) (Fin N) ℂ → ℂ}

theorem GlobalTheory.FrameLog.keeps_par (hf : DifferentiableOn ℂ f Ω) (hΩ : ∀ m ∈ Ω, ∀ g, Par p g → m * g ∈ Ω)
    (hB : ∀ m ∈ Ω, ∀ b : Matrix (Fin N) (Fin N) ℂ, b.det ≠ 0 → (∀ a c, c < a → b a c = 0) → f (m * b) = f m)
    {g : Matrix (Fin N) (Fin N) ℂ} (hg : Par p g) : ∀ m ∈ Ω, f (m * g) = f m := by sorry
