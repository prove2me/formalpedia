-- Prove2me | Theorems.hex_92.hex_73.Thm_GlobalTheory_ThK_RankRed_MeanConst_rightInv
-- name    : GlobalTheory.ThK.RankRed.MeanConst.rightInv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:04:32.24234+00:00
-- url     : https://prove2.me/theorems/9273b978-f0a1-5970-b8d6-5e6220aa1d15
-- title:
--   Mean Const: right Inv
-- statement:
--   The Mean Const construction uses the right Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanEqMeanConstTerm.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanEqMeanConstTerm.lean#L12-L33

import Mathlib
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
import Definitions.hex_97.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanEqMeanConstTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RankRed GlobalTheory.ThK.RankRed.MeanConst
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.ThK.RankRed.MeanConst.rightInv (Γ : Subgroup G) [Countable Γ] (ν : Measure G) [ν.IsHaarMeasure] {𝓝 : Set G}
    (h𝓝 : IsFundamentalDomain Γ 𝓝 ν) (hfin : ν 𝓝 ≠ ⊤) : ν.IsMulRightInvariant := by sorry
