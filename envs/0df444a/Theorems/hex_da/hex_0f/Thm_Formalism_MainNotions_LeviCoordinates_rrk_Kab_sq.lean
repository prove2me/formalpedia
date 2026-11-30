-- Prove2me | Theorems.hex_da.hex_0f.Thm_Formalism_MainNotions_LeviCoordinates_rrk_Kab_sq
-- name    : Formalism.MainNotions.LeviCoordinates.rrk_Kab_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:22:43.181983+00:00
-- url     : https://prove2.me/theorems/da0f8b5c-140d-5746-8be7-e91dd726a4da
-- title:
--   Levi Coordinates: rrk Kab sq
-- statement:
--   The Levi Coordinates construction uses the rrk Kab sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L20-L33

import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G}
  [μ.IsMulLeftInvariant] {Γ : Subgroup G} [Countable Γ] {D : Set G} {φ : G → ℂ}

theorem Formalism.MainNotions.LeviCoordinates.rrk_Kab_sq (h : rr_FD μ Γ D) (hφm : Measurable φ) (hsa : ∀ z, φ z⁻¹ = star (φ z)) (x : G) :
    ∫⁻ y in D, (rrk_Kab Γ φ x y) ^ 2 ∂μ = ∑' γ : Γ, rrk_Psi μ φ (x⁻¹ * (γ : G) * x) := by sorry
