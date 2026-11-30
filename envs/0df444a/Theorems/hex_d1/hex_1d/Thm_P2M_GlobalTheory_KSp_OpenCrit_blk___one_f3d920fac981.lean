-- Prove2me | Theorems.hex_d1.hex_1d.Thm_P2M_GlobalTheory_KSp_OpenCrit_blk___one_f3d920fac981
-- name    : P2M_GlobalTheory_KSp_OpenCrit_blk___one_f3d920fac981
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:07:04.666726+00:00
-- url     : https://prove2.me/theorems/d11dca79-6bb3-419d-a748-e9ebe4e266e0
-- title:
--   P2 M Global Theory KSp Open Crit blk   one f3d920fac981: P2 M Global Theory KSp Open Crit blk   one f3d920fac981
-- statement:
--   The P2 M Global Theory KSp Open Crit blk   one f3d920fac981 construction uses the P2 M Global Theory KSp Open Crit blk   one f3d920fac981 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenSubgroupOfSiegelAndOppositeNhds.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenSubgroupOfSiegelAndOppositeNhds.lean#L96-L97

import Mathlib
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_ed.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadExtTopologyStatement
import Definitions.hex_e8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSubgroupOfSiegelAndOppositeNhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary Filter Topology
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
noncomputable section
open GlobalTheory GlobalTheory.KSp GlobalTheory.KSp.OpenCrit
variable {F : Type} [Field F] {E : Type} [Field E] [Algebra F E] (c : E →ₐ[F] E)
  {ν : Type} [Fintype ν] [DecidableEq ν]
variable [TopologicalSpace E] [IsTopologicalRing E] [ContinuousInv₀ E] [T2Space E]

theorem P2M_GlobalTheory_KSp_OpenCrit_blk___one_f3d920fac981 : (mat c (1 : UG c (stdJ ν E))).toBlocks₂₁ = 0 := by sorry

alias «GlobalTheory».«KSp».«OpenCrit».«blk₂₁_one» := P2M_GlobalTheory_KSp_OpenCrit_blk___one_f3d920fac981
