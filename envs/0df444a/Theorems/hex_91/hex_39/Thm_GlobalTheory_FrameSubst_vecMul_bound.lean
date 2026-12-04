-- Prove2me | Theorems.hex_91.hex_39.Thm_GlobalTheory_FrameSubst_vecMul_bound
-- name    : GlobalTheory.FrameSubst.vecMul_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:00:38.531308+00:00
-- url     : https://prove2.me/theorems/9139eb1a-51b9-5a48-b8b9-b5bb573d3c41
-- title:
--   Frame Subst: vec Mul bound
-- statement:
--   The Frame Subst construction uses the vec Mul bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PrimitiveFrameDatumBlockSubstitution.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PrimitiveFrameDatumBlockSubstitution.lean#L11-L18

import Mathlib
import Definitions.hex_bc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftResMulSub
import Definitions.hex_27.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimitiveFrameDatumBlockSubstitution
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory GlobalTheory.FrameSubst

theorem GlobalTheory.FrameSubst.vecMul_bound {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : Type} [Fintype n] [DecidableEq n] {G : GL n k} (hG : G ∈ KO k n) (c : k) (x : n → k)
    (hx : ∀ j, valuation k (x j) ≤ valuation k c) (j : n) : valuation k ((x ᵥ* G.val) j) ≤ valuation k c := by sorry
