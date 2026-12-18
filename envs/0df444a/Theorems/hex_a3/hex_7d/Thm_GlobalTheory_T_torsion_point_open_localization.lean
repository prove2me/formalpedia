-- Prove2me | Theorems.hex_a3.hex_7d.Thm_GlobalTheory_T_torsion_point_open_localization
-- name    : GlobalTheory.T.torsion_point_open_localization
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T22:37:09.757025+00:00
-- url     : https://prove2.me/theorems/a37d0fb1-6060-5e94-af4f-9f636010732c
-- title:
--   T: torsion point open localization
-- statement:
--   The T construction uses the torsion point open localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeAffineOpenStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeAffineOpenStatement.lean#L16-L17

import Mathlib
import Definitions.hex_85.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeAffineOpen
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_05.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeAffineOpenStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.T.torsion_point_open_localization : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (C D : Type) [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (ψ : C →ₐ[R] D) (j : Tors G N C) (W : G.left.Opens) (P : PrimeSpectrum D), (torsMap ψ j).1.left P ∈ W → ∃ e : C, ψ e ∉ P.asIdeal ∧ Set.range (torsMap (IsScalarTower.toAlgHom R C (Localization.Away e)) j).1.left ⊆ W := by sorry
