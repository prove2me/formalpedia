-- Prove2me | Theorems.hex_b9.hex_12.Thm_GlobalTheory_Mean4O_CalcModel_numOn_of
-- name    : GlobalTheory.Mean4O.CalcModel.numOn_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:41:49.444694+00:00
-- url     : https://prove2.me/theorems/b91214a5-1761-5436-b2a1-942205b88d6c
-- title:
--   Calc Model: num On of
-- statement:
--   The Calc Model construction uses the num On of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L180-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCalcNumOn.lean#L180-L222

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_32.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassPotential
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory GlobalTheory.ArInt GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CalcModel
open InhabCalc
variable {e : ℕ} {M : Man e} {ι : Type} [Fintype ι] (P : ι → M.Pot) (hP : ∀ i σ, IsPotential (M.A σ) (P i σ))
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}

theorem GlobalTheory.Mean4O.CalcModel.numOn_of (H : Published.ArChange) (hX : IsArithVar p e) {ε : (k →+* ℂ) → Fin (M.n + 1)}
    {π : ∀ σ, CxPts p σ → M.X (ε σ)} {ν : ℝ} {L : ι → HermLB p} (K : Calc M) (v : ι → K.V)
    (hC : K.ChernOn ε π ν L v)
    (h0 : ∀ n : ι → ℤ, (comb L n).IsSelfInter (ν * K.top (∑ i, (n i : ℝ) • v i))) : K.NumOn ε π ν L v := by sorry
