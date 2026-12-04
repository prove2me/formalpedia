-- Prove2me | Theorems.hex_d3.hex_45.Thm_Formalism_L2_SG_TermOp_IdBlocks_schur_cross
-- name    : Formalism.L2.SG.TermOp.IdBlocks.schur_cross
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:37.004426+00:00
-- url     : https://prove2.me/theorems/d3458310-e8df-5cfb-97ae-43b08f78595f
-- title:
--   Id Blocks: schur cross
-- statement:
--   The Id Blocks construction uses the schur cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L464-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L464-L518

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G V V' : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']

theorem Formalism.L2.SG.TermOp.IdBlocks.schur_cross (H : Set G) (π : G → (V →L[ℂ] V)) (σ : G → (V' →L[ℂ] V')) (μ : Measure G) [IsFiniteMeasure μ]
    (hc : μ Hᶜ = 0) (hm : ∀ g ∈ H, ∀ h ∈ H, π (g * h) = π g * π h)
    (hmσ : ∀ g ∈ H, ∀ h ∈ H, σ (g * h) = σ g * σ h)
    (hu : ∀ g ∈ H, ∀ x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (huσ : ∀ g ∈ H, ∀ x y, ⟪σ g x, σ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hi : ∀ g ∈ H, μ.map (fun x => g * x) = μ) (hmeas : ∀ g : G, Measurable (fun x : G => g * x))
    (hs : ∀ x, AEStronglyMeasurable (fun g => π g x) μ) (hsσ : ∀ x, AEStronglyMeasurable (fun g => σ g x) μ)
    (hne : ∀ T : V' →ₗ[ℂ] V, (∀ h ∈ H, ∀ x, T (σ h x) = π h (T x)) → T = 0) (w ξ : V) (w' η : V') :
    ∫ g, starRingEnd ℂ ⟪π g w, ξ⟫_ℂ * ⟪σ g w', η⟫_ℂ ∂μ = 0 := by sorry
