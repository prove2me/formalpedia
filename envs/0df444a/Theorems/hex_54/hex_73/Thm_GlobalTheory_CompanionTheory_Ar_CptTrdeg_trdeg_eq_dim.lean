-- Prove2me | Theorems.hex_54.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_CptTrdeg_trdeg_eq_dim
-- name    : GlobalTheory.CompanionTheory.Ar.CptTrdeg.trdeg_eq_dim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:56:41.504885+00:00
-- url     : https://prove2.me/theorems/54739799-779d-40fc-a87c-cfb99c126d95
-- title:
--   Cpt Trdeg: trdeg eq dim
-- statement:
--   The Cpt Trdeg construction uses the trdeg eq dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericTrdegEqDimension.lean#L73-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericTrdegEqDimension.lean#L73-L134

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_69.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsOpenImmersionIsStandardSmoothOfRelativeD
import Definitions.hex_2e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTrdegEqDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CptTrdeg
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.Ar.CptTrdeg.trdeg_eq_dim : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (Ω₀ : Type) [Field Ω₀] (ξ₀ : Spec (CommRingCat.of Ω₀) ⟶ Y.X) (Ω : Type) [Field Ω] (x : Sp Ω ⟶ Xo.XF c) (i : Ω₀ →+* Ω), Function.Injective β → IsCptGen ξ₀ → x ≫ Y.j = Spec.map (CommRingCat.ofHom i) ≫ ξ₀ → Algebra.trdeg ℤ Ω₀ = ((D.dim : ℕ) : Cardinal) := by sorry
