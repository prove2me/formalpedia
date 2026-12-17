-- Prove2me | Theorems.hex_aa.hex_3a.Thm_UpperTheory_dual_number_tangent_coordinates
-- name    : UpperTheory.dual_number_tangent_coordinates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:23:04.944071+00:00
-- url     : https://prove2.me/theorems/aa3a6880-4679-5185-ab05-6438990d3a6b
-- title:
--   Upper Theory: dual number tangent coordinates
-- statement:
--   The Upper Theory construction uses the dual number tangent coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/DualNumberTangentCoordinates.lean#L321-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/DualNumberTangentCoordinates.lean#L321-L339

import Mathlib
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_37.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricFrameEqRiemannFormAtInteriorPoint
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFull
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebra
import Definitions.hex_ed.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHolds
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_6a.hex_d1.Def_Development_AutomorphicArithmetic_DivisorFrames_DualNumberTangentCoordinates
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieRead

theorem UpperTheory.dual_number_tangent_coordinates :
    ∀ (D : D7) (O : Setup D) (y : Pt O.s) (K : Type) [Field K] [NumberField K] (F : SemiFib K) (ι : K →+* Qb), FibTie O y F ι → ∀ (p : ℕ) [Fact p.Prime] (io : Qb →+* ℂ_[p]) (U : Fin F.P₀.g → (Sp (DualNumber ℂ_[p]) ⟶ O.s.T.Z.t.G.left)), (∀ (k : Fin F.P₀.g) (x : Letter O.S.Dw), (letters O.S.Dw)[(k : ℕ)]? = some x → U k = spMap (dualMap io) ≫ y.u x.1 x.2) → ∀ (c : Fin F.P₀.g → ℂ_[p]) (w : Sp (DualNumber ℂ_[p]) ⟶ O.s.T.Z.t.G.left), IsCombAtG O.s.T.Z.t (spMap io ≫ y.y ≫ genι O.s.T.Z) U c w → (w ∈ latDR O.s.T.Z.t (spMap io ≫ y.y ≫ genι O.s.T.Z) ↔ ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (v : Fin n → Fin F.P₀.g → K), (∀ m, ‖a m‖ ≤ 1) ∧ (∀ m, v m ∈ F.lieLat) ∧ c = ∑ m, a m • fun i => io (ι (v m i))) := by sorry
