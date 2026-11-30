-- Prove2me | Theorems.hex_81.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_top_le_wchart_iff
-- name    : GlobalTheory.CompanionTheory.Ar.SecTheta.top_le_wchart_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:12:30.976001+00:00
-- url     : https://prove2.me/theorems/811fc9e5-90de-452c-b587-bd7d00a7ec90
-- title:
--   Sec Theta: top le wchart iff
-- statement:
--   The Sec Theta construction uses the top le wchart iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaBasisOfFactor.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaBasisOfFactor.lean#L18-L22

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {X Y : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.Ar.SecTheta.top_le_wchart_iff (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (y : Sp ℂ ⟶ Y)
    (j : K → L.ι) : ⊤ ≤ y ⁻¹ᵁ LB.wchart L φ j ↔ ∀ k, ⊤ ≤ (y ≫ φ k) ⁻¹ᵁ L.U (j k) := by sorry
