-- Prove2me | Theorems.hex_4c.hex_f7.Thm_GlobalTheory_T_torsion_point_spreads_out
-- name    : GlobalTheory.T.torsion_point_spreads_out
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:29:03.72247+00:00
-- url     : https://prove2.me/theorems/4cf7572f-c20e-5fc0-8f4f-387390e8280a
-- title:
--   T: torsion point spreads out
-- statement:
--   The T construction uses the torsion point spreads out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointSpreadsOutStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointSpreadsOutStatement.lean#L16-L17

import Mathlib
import Definitions.hex_87.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSpreadsOut
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_09.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSpreadsOutStatement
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

theorem GlobalTheory.T.torsion_point_spreads_out : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (k : Type) [Field k] [Algebra R k] (z : Tors G N k), ∃ (r : R) (ψ : Localization.Away r →ₐ[R] k) (z' : Tors G N (Localization.Away r)), torsMap ψ z' = z := by sorry
