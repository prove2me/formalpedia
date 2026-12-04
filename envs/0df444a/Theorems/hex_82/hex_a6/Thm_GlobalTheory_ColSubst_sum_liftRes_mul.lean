-- Prove2me | Theorems.hex_82.hex_a6.Thm_GlobalTheory_ColSubst_sum_liftRes_mul
-- name    : GlobalTheory.ColSubst.sum_liftRes_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:46:02.15559+00:00
-- url     : https://prove2.me/theorems/82a6ae14-b514-57fe-9ead-97986f9a0bac
-- title:
--   Col Subst: sum lift Res mul
-- statement:
--   The Col Subst construction uses the sum lift Res mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftResMulSub.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftResMulSub.lean#L26-L45

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_bc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftResMulSub
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
open GlobalTheory GlobalTheory.ColSubst
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ColSubst.sum_liftRes_mul {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] {ϖ : kˣ} (hϖ : IsUnif ϖ) (e : ℕ)
    (N N' : Matrix C C 𝒪[k]) (hN : N * N' = 1) (F : Matrix A C k → ℂ)
    (hF : ∀ T Z : Matrix A C k, (∀ i j, valuation k (Z i j) ≤ valuation k ((ϖ ^ e : kˣ) : k)) → F (T + Z) = F T) :
    ∑ T : A → C → Res k e, F (liftRes T * N.map (fun x => (x : k))) = ∑ T : A → C → Res k e, F (liftRes T) := by sorry
