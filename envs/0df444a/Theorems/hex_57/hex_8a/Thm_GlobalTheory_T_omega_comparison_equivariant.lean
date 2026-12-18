-- Prove2me | Theorems.hex_57.hex_8a.Thm_GlobalTheory_T_omega_comparison_equivariant
-- name    : GlobalTheory.T.omega_comparison_equivariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:19:09.073161+00:00
-- url     : https://prove2.me/theorems/578ae5dc-e5ad-5f6d-b239-89faa7be2d0a
-- title:
--   T: omega comparison equivariant
-- statement:
--   The T construction uses the omega comparison equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaComparisonEquivariantStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaComparisonEquivariantStatement.lean#L16-L17

import Mathlib
import Definitions.hex_e9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonEquivariant
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_63.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonEquivariantStatement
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.omega_comparison_equivariant : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [CharZero R] (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A] (GG : PDivGroup p R) (θ : TorsionMap A GG) (c : Pdiv.omega A →ₗ[R] GG.omega), θ.IsOmega c → ∀ (f : A ⟶ A) (g : GG ⟶ GG), IsMonHom f → θ.Intertwines f g → ∀ w w' : Pdiv.omega A, (∀ x x' : Pdiv.LieG A, x'.1 = x.1 ≫ f → w'.1 x = w.1 x') → c w' = omegaMap GG GG g (c w) := by sorry
