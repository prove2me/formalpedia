-- Prove2me | Theorems.hex_9b.hex_75.Thm_P2M_GlobalTheory_ZH_heisSys___ne_one_04d4f5c27b5f
-- name    : P2M_GlobalTheory_ZH_heisSys___ne_one_04d4f5c27b5f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:38.002057+00:00
-- url     : https://prove2.me/theorems/9b75f4d3-eea1-54b6-a0aa-f1d7c83aff4d
-- title:
--   P2 M Global Theory ZH heis Sys   ne one 04d4f5c27b5f: P2 M Global Theory ZH heis Sys   ne one 04d4f5c27b5f
-- statement:
--   The P2 M Global Theory ZH heis Sys   ne one 04d4f5c27b5f construction uses the P2 M Global Theory ZH heis Sys   ne one 04d4f5c27b5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L735-L742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L735-L742

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
variable {o : Type} (Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [IsFractionRing o Ω]
variable {r N : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) {ζ : o} (hζ : IsPrimitiveRoot ζ ((r * N) ^ 2))
  (hu : IsUnit ((r * N : ℕ) : o))
variable (hodd : Odd N) (ϖ : o) (hϖ : ϖ ≠ 0)

theorem P2M_GlobalTheory_ZH_heisSys___ne_one_04d4f5c27b5f [Nontrivial o] :
    (heisSys Ω hN hr hζ hu hodd ϖ hϖ).ρ (Pi.single (.inl (0 : Fin 1)) 1) ≠ 1 := by sorry

alias «GlobalTheory».«ZH».«heisSys_ρ_ne_one» := P2M_GlobalTheory_ZH_heisSys___ne_one_04d4f5c27b5f
