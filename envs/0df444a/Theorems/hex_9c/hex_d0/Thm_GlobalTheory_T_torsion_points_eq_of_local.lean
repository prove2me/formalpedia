-- Prove2me | Theorems.hex_9c.hex_d0.Thm_GlobalTheory_T_torsion_points_eq_of_local
-- name    : GlobalTheory.T.torsion_points_eq_of_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:37:46.08182+00:00
-- url     : https://prove2.me/theorems/9cd0b55b-e027-5315-91f3-a6644145a5bb
-- title:
--   T: torsion points eq of local
-- statement:
--   The T construction uses the torsion points eq of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionKernelFinitePresentationStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionKernelFinitePresentationStatement.lean#L16-L17

import Mathlib
import Definitions.hex_af.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionKernelFinitePresentation
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionKernelFinitePresentationStatement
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

theorem GlobalTheory.T.torsion_points_eq_of_local : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (B : Type) [CommRing B] [Algebra R B], ∀ z z' : Tors G N B, (∀ P : PrimeSpectrum B, ∃ f : B, f ∉ P.asIdeal ∧ torsMap (IsScalarTower.toAlgHom R B (Localization.Away f)) z = torsMap (IsScalarTower.toAlgHom R B (Localization.Away f)) z') → z = z' := by sorry
