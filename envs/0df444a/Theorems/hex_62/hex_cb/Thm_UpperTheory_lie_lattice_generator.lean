-- Prove2me | Theorems.hex_62.hex_cb.Thm_UpperTheory_lie_lattice_generator
-- name    : UpperTheory.lie_lattice_generator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:00:46.657743+00:00
-- url     : https://prove2.me/theorems/62cb29d4-bf70-5947-b476-0fab9e337f69
-- title:
--   Upper Theory: lie lattice generator
-- statement:
--   The Upper Theory construction uses the lie lattice generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieLatticeGenerator.lean#L72-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieLatticeGenerator.lean#L72-L119

import Mathlib
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_37.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricFrameEqRiemannFormAtInteriorPoint
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_be.hex_de.Def_Development_AutomorphicArithmetic_DivisorFrames_LieLatticeGenerator
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieRead

theorem UpperTheory.lie_lattice_generator :
    ∀ (D : D7) (O : Setup D) (K : Type) [Field K] [NumberField K] (F : SemiFib K) (τ : D.host.E →+* ℂ) (i : ℕ) (hi : i < O.S.Dw.mult τ), F.P₀.g = (letters O.S.Dw).length → ∃ q : Fin F.P₀.g, (letters O.S.Dw)[(q : ℕ)]? = some ⟨τ, ⟨i, hi⟩⟩ ∧ stepVec O F τ i = Pi.single q 1 ∧ (stepIdeal O F τ i).FG ∧ (∃ v ∈ F.lieLat, (∀ k : Fin F.P₀.g, k ∉ {k : Fin F.P₀.g | ∃ x : Letter O.S.Dw, x.1 = τ ∧ (x.2 : ℕ) < i + 1 ∧ (letters O.S.Dw)[(k : ℕ)]? = some x} → v k = 0) ∧ v q ≠ 0) ∧ (stepIdeal O F τ i : Set K) = {b : K | ∃ v ∈ F.lieLat, (∀ k : Fin F.P₀.g, k ∉ {k : Fin F.P₀.g | ∃ x : Letter O.S.Dw, x.1 = τ ∧ (x.2 : ℕ) < i + 1 ∧ (letters O.S.Dw)[(k : ℕ)]? = some x} → v k = 0) ∧ b = v q} := by sorry
