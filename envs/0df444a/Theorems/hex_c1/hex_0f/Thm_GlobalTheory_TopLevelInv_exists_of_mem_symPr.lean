-- Prove2me | Theorems.hex_c1.hex_0f.Thm_GlobalTheory_TopLevelInv_exists_of_mem_symPr
-- name    : GlobalTheory.TopLevelInv.exists_of_mem_symPr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:33:26.455347+00:00
-- url     : https://prove2.me/theorems/c10f3f5b-d69e-5a43-8348-1591e153160c
-- title:
--   Top Level Inv: exists of mem sym Pr
-- statement:
--   The Top Level Inv construction uses the exists of mem sym Pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValuationGdetKapAt.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValuationGdetKapAt.lean#L56-L67

import Mathlib
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProdPartialEqZero
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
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
noncomputable section
open GlobalTheory GlobalTheory.TopLevelInv
variable {k : Type} [Field k]
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}

theorem GlobalTheory.TopLevelInv.exists_of_mem_symPr {G : Grid k} (hs : 1 ≤ G.s) {J : G.Level} {g : G.VertexGroup} {j : ℕ} (hj : j < G.m)
    {κ : GL (Fin (topRank G j)) k} (hκ : κ ∈ symPr (conjLevel hs J g hj)) :
    ∃ u ∈ J (G.m, j), ∃ v ∈ symN k (Fin (topRank G j)) (G.m - 1 - j),
      toFrame hs hj (g (G.m, j) * u * (g (G.m, j))⁻¹) = v * embX _ κ ∧ gdet κ = gdet u := by sorry
