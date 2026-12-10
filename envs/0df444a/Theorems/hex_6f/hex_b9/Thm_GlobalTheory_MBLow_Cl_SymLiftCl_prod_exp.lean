-- Prove2me | Theorems.hex_6f.hex_b9.Thm_GlobalTheory_MBLow_Cl_SymLiftCl_prod_exp
-- name    : GlobalTheory.MBLow.Cl.SymLiftCl.prod_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:44:20.513954+00:00
-- url     : https://prove2.me/theorems/6fb99db6-e5d3-51dc-a452-ffcc17021583
-- title:
--   Sym Lift Cl: prod exp
-- statement:
--   The Sym Lift Cl construction uses the prod exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymLiftTorsionPointClassicalAction.lean#L235-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymLiftTorsionPointClassicalAction.lean#L235-L243

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_58.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEntireMulEqZero
import Definitions.hex_c3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymmetricLiftTorsionPointActionOnTheta
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_InVVwIffOfNotTorsion
import Definitions.hex_43.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymLiftTorsionPointClassicalAction
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.SymLiftCl
open GlobalTheory.ThetaFn GlobalTheory.SymLiftFrame GlobalTheory.CubeValues GlobalTheory.SymmetricSemicharacter
variable {g : ℕ}
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {u : HolUnif A L g}
variable {T : Over (Sp ℂ)} {p : 𝟙_ (Over (Sp ℂ)) ⟶ T}
variable {J : (Sp ℂ ⟶ A.left) → L.ι}
variable {k : ℤ} {Θ : ThetaGrp A L k T} {x : Fin g → ℂ} {r : (Fin g → ℂ) → ℂ}
variable {τ : Matrix (Fin g) (Fin g) ℂ} {a b : Fin g → ℂ}

theorem GlobalTheory.MBLow.Cl.SymLiftCl.prod_exp (c s : ℂ) (n : ℕ) :
    ∏ i ∈ Finset.range n, c * Complex.exp (2 * (i * s)) = c ^ n * Complex.exp (n * (n - 1) * s) := by sorry
