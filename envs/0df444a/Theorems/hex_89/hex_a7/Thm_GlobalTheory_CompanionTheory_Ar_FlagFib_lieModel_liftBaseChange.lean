-- Prove2me | Theorems.hex_89.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_FlagFib_lieModel_liftBaseChange
-- name    : GlobalTheory.CompanionTheory.Ar.FlagFib.lieModel_liftBaseChange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:52:45.37884+00:00
-- url     : https://prove2.me/theorems/89a7ab8c-5cbf-5e79-9a37-dcedf2c99863
-- title:
--   Flag Fib: lie Model lift Base Change
-- statement:
--   The Flag Fib construction uses the lie Model lift Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLieModelBaseChange.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLieModelBaseChange.lean#L16-L37

import Mathlib
import Definitions.hex_65.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSubFibreSubFib
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_7e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelBaseChange
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagFib
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.FlagFib.lieModel_liftBaseChange : ∀ (X : Scheme.{0}) (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (x : Sp R ⟶ X) (V : Type) [AddCommGroup V] [Module R V] (M : LieModel G x V), ∃ (T : Type) (_ : AddCommGroup T) (_ : Module R' T) (_ : Module R T) (_ : IsScalarTower R R' T) (M' : LieModel G (spMap (algebraMap R R') ≫ x) T) (j : V →ₗ[R] T), (∀ e, M.Lifts (algebraMap R R') (𝟙 G.left) e (M'.pt (j e))) ∧ IsBaseChange R' j := by sorry
