-- Prove2me | Theorems.hex_d9.hex_9d.Thm_GlobalTheory_HostJumpWin_key_sets
-- name    : GlobalTheory.HostJumpWin.key_sets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:02:48.516934+00:00
-- url     : https://prove2.me/theorems/d99d88ff-9472-5c8b-8ab8-3079834cf00b
-- title:
--   Host Jump Win: key sets
-- statement:
--   The Host Jump Win construction uses the key sets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmJumpSetup.lean#L226-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmJumpSetup.lean#L226-L340

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAll
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmJumpSetup
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.HostJumpWin
open Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}

theorem GlobalTheory.HostJumpWin.key_sets (L : SizeData₂ D) (hJb : CloudCentreDistance L) (hJc : jcCondition L) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ D.R.m)
    (ρ : D.what₂.Tau) (up : Bool)
    (hlo : L.etaSz + D.R.t + 1 + ((D.R.t : ℝ) - 1) / 2 < (sz D j ρ : ℝ))
    (hhi : (sz D j ρ : ℝ) ≤ L.sc.b + L.etaSz + 1) :
    ∃ (s : ℤ) (Jc Jl : Finset ℤ),
      L.etaSz + D.R.t + 1 < (s : ℝ) ∧ (s : ℝ) ≤ L.sc.b + L.etaSz + D.R.t + 1 ∧
      Jc.card = D.R.k - 1 ∧ Jl.card = D.R.m ∧
      (∀ a ∈ Jl,
          ((-L.etaSz + ((D.R.t : ℝ) - 1) / 2 ≤ (a : ℝ) ∧ a ≤ -2) ∨
            ((D.R.t : ℤ) + 1 ≤ a ∧ (a : ℝ) ≤ L.etaSz + ((D.R.t : ℝ) - 1) / 2)) ∧
          ¬ (0 ≤ a ∧ a < D.R.t) ∧ a ≠ -1 ∧ a ≠ D.R.t) ∧
      (up = true → ∀ a ∈ Jc, s ≤ a ∧ (a : ℝ) ≤ s + L.Sc) ∧
      (up = false → ∀ a ∈ Jc, -((s : ℝ) + L.Sc) ≤ a ∧ a ≤ -s) ∧
      ∀ a : ℤ, (a : ℚ) ∈ JJ D up j ρ ↔ a ∈ Jc ∨ a ∈ Jl ∨ (0 ≤ a ∧ a < D.R.t) := by sorry
