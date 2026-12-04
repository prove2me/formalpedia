-- Prove2me | Theorems.hex_bc.hex_35.Thm_Formalism_L2_SG_AllRowsOf_exists_lab
-- name    : Formalism.L2.SG.AllRowsOf.exists_lab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:48:38.237847+00:00
-- url     : https://prove2.me/theorems/bc351080-47df-5626-89f1-ed628a62e2a5
-- title:
--   All Rows Of: exists lab
-- statement:
--   The All Rows Of construction uses the exists lab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L763-L828
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L763-L828

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_af.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniUpMul
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Polynomial Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AllRowsOf
open Classical

theorem Formalism.L2.SG.AllRowsOf.exists_lab {α : Type} [DecidableEq α] (T : Finset α) (m : α → ℕ) (good : α → Prop) [DecidablePred good]
    (Dg N : ℕ) (G : Fin Dg → α) (hGT : ∀ σ, G σ ∈ T) (hGg : ∀ σ, good (G σ))
    (hcnt : ∀ t ∈ T, good t → (Finset.univ.filter fun σ => G σ = t).card = m t)
    (hN : N = ∑ t ∈ T, m t) :
    ∃ (lab : Fin N → α) (inc : Fin Dg → Fin N), (∀ τ, lab τ ∈ T) ∧
      (∀ S : Set α, Nat.card {τ // lab τ ∈ S} = ∑ t ∈ T, if t ∈ S then m t else 0) ∧
      Function.Injective inc ∧ (∀ σ, lab (inc σ) = G σ) ∧ ∀ τ, good (lab τ) ↔ τ ∈ Set.range inc := by sorry
