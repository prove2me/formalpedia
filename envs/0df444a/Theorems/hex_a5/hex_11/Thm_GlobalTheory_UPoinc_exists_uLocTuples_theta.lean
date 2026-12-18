-- Prove2me | Theorems.hex_a5.hex_11.Thm_GlobalTheory_UPoinc_exists_uLocTuples_theta
-- name    : GlobalTheory.UPoinc.exists_uLocTuples_theta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:47:45.146674+00:00
-- url     : https://prove2.me/theorems/a511e4be-c0ed-501d-8e14-cf4aa7e88cbe
-- title:
--   UPoinc: exists u Loc Tuples theta
-- statement:
--   The UPoinc construction uses the exists u Loc Tuples theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteThetaTuplesLeastOrdersUnitary.lean#L17-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteThetaTuplesLeastOrdersUnitary.lean#L17-L185

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_30.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingEqUniformiserZpowMulUnitStatement
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserZpowMulUnitExponentUniqueStatement
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelValueProdZpowLocalUnitsStatement
import Definitions.hex_d4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryComparisonLatticePeriodsAtPointStatement
import Definitions.hex_c8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastIntCombinationMinimiserCellUnitaryStatement
import Definitions.hex_0f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteThetaTuplesLeastOrdersUnitary
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_de.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_IsUnifBase_out
import Theorems.hex_4f.hex_b6.Thm_GlobalTheory_PolFan_CarDim_Tw_TwEval_evalZ
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical

theorem GlobalTheory.UPoinc.exists_uLocTuples_theta : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H), 1 ≤ Dw.p + Dw.q → ∀ φ : InvFun (𝓞 E), IsPolFan H.bar (min Dw.p Dw.q) φ → ∀ (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (C : UCompact Xo c) (X₁ : USetup C), ∃ (ι : ℕ) (K : Type) (_ : Fintype K) (Jk : K → Type) (_ : ∀ k, Fintype (Jk k)) (t : ∀ k, Jk k → X₁.Ω₁), 1 ≤ ι ∧ (∀ k j, t k j ≠ 0) ∧ ∀ (M : RatModel X₁.o₁ X₁.Ω₁) (U₀ : M.Z.Opens) (EE : M.Lat X₁.S.J) (out : ZHOut X₁.ρ M U₀ EE), X₁.S.admitted M U₀ → X₁.S.IsEE M U₀ EE → ∀ x : M.Z, ∃ k, ∀ (T : UTrait Xo c) (ξ : Sp T.V ⟶ M.Z), (∃ ξ₀ : Sp (FractionRing T.V) ⟶ U₀.toScheme, ξ₀ ≫ U₀.ι = jK T.V ≫ ξ ∧ X₁.Lies (ξ₀ ≫ out.u₀) T.y) → ξ (IsLocalRing.closedPoint T.V) ⤳ x → ∃ a : ℕ, (a : ℝ) = ι * φ.evalZ T.be ∧ (∀ j, UOrdGe M T ξ (t k j) a) ∧ ∃ j, UOrdEq M T ξ (t k j) a := by sorry
