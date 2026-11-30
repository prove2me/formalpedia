-- Prove2me | Theorems.hex_49.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_formallySmooth_atPrime
-- name    : GlobalTheory.CompanionTheory.Ar.SmoothChange.formallySmooth_atPrime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:09:32.845137+00:00
-- url     : https://prove2.me/theorems/498fe1f0-417b-57ee-8e9c-cefa5731c3d5
-- title:
--   Smooth Change: formally Smooth at Prime
-- statement:
--   The Smooth Change construction uses the formally Smooth at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsCompatibleAlongMap.lean#L200-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsCompatibleAlongMap.lean#L200-L229

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_82.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsCompatibleAlongMap
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SmoothChange
variable {Ω : Type} [Field Ω] [CharZero Ω] {X₁ X₂ : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.Ar.SmoothChange.formallySmooth_atPrime {κ₁ κ₂ : Type} {x₁ : κ₁ → Ω} {x₂ : κ₂ → Ω}
    {ξ₁ : Spec (CommRingCat.of Ω) ⟶ X₁} {ξ₂ : Spec (CommRingCat.of Ω) ⟶ X₂} {g : X₂ ⟶ X₁}
    (tie₁ : CoordTie ℤ ξ₁ x₁) (tie₂ : CoordTie ℤ ξ₂ x₂) (dom : Dominates ξ₂ ξ₁ g (RingHom.id Ω))
    (sm : ∀ c, x₁ c ≠ 0 → Algebra.FormallySmooth ℚ (chRing ℚ x₁ c))
    (iso : ∀ q ∈ genFib ξ₁, IsoAt ξ₂ g (RingHom.id Ω) q) {c : κ₂} (hc : x₂ c ≠ 0)
    (P : Ideal (chRing ℚ x₂ c)) [P.IsPrime] : Algebra.FormallySmooth ℚ (Localization.AtPrime P) := by sorry
