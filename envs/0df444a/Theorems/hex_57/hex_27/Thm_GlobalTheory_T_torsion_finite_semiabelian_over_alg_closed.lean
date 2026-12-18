-- Prove2me | Theorems.hex_57.hex_27.Thm_GlobalTheory_T_torsion_finite_semiabelian_over_alg_closed
-- name    : GlobalTheory.T.torsion_finite_semiabelian_over_alg_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:09:26.706689+00:00
-- url     : https://prove2.me/theorems/57273a34-8f5b-5b01-968b-7d980542dc78
-- title:
--   T: torsion finite semiabelian over alg closed
-- statement:
--   The T construction uses the torsion finite semiabelian over alg closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFiniteSemiabelianOverAlgClosedStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFiniteSemiabelianOverAlgClosedStatement.lean#L16-L17

import Mathlib
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFiniteSemiabelianOverAlgClosed
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_2f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFiniteSemiabelianOverAlgClosedStatement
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

theorem GlobalTheory.T.torsion_finite_semiabelian_over_alg_closed : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → Finite (Tors G N K) := by sorry
