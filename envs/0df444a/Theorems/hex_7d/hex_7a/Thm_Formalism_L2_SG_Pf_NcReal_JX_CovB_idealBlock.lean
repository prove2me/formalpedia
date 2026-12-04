-- Prove2me | Theorems.hex_7d.hex_7a.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_idealBlock
-- name    : Formalism.L2.SG.Pf.NcReal.JX.CovB.idealBlock
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:40:31.55348+00:00
-- url     : https://prove2.me/theorems/7d7aba9f-5ab4-56d6-8713-fb2003a2428c
-- title:
--   Cov B: ideal Block
-- statement:
--   The Cov B construction uses the ideal Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/EmbVHomInjective.lean#L99-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/EmbVHomInjective.lean#L99-L157

import Mathlib
import Definitions.hex_8e.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCC
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_dc.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MeasurablePhiInv
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.NcReal.JX.CovB.idealBlock (I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) (hI : I ≠ 0) :
    Countable (AddSubgroup.closure (embV X '' (I : Set D.host.E))) ∧
    (∃ F : Set (InfinitePlace X.B.I.F → ℂ), MeasurableSet F ∧
      ∀ v, ∃! a : AddSubgroup.closure (embV X '' (I : Set D.host.E)), (a : InfinitePlace X.B.I.F → ℂ) + v ∈ F) ∧
    ∀ F : Set (InfinitePlace X.B.I.F → ℂ), MeasurableSet F →
      (∀ v, ∃! a : AddSubgroup.closure (embV X '' (I : Set D.host.E)), (a : InfinitePlace X.B.I.F → ℂ) + v ∈ F) →
        volume F = ENNReal.ofReal ((FractionalIdeal.absNorm I : ℝ) * 2⁻¹ ^ Fintype.card (InfinitePlace X.B.I.F) *
          |(discr X.B.I.F : ℝ)|) := by sorry
