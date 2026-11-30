-- Prove2me | Theorems.hex_94.hex_92.Thm_GroundTheory_PAdicHodge_NormTower_Fam_equivFrac_add
-- name    : GroundTheory.PAdicHodge.NormTower.Fam.equivFrac_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T09:57:23.104455+00:00
-- url     : https://prove2.me/theorems/9492ac88-55c3-45e0-a0bd-4edb9f2f5657
-- title:
--   Fam: equiv Frac add
-- statement:
--   The Fam construction uses the equiv Frac add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsField.lean#L364-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsField.lean#L364-L365

import Mathlib
import Definitions.hex_9f.hex_f6.Def_GroundTheory_PAdicHodge_FieldOfNormsRing
import Definitions.hex_17.hex_24.Def_GroundTheory_PAdicHodge_FieldOfNormsField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] {p : ℕ}
open GroundTheory.PAdicHodge.NormTower
variable (t : NormTower K Ω p)
open GroundTheory.PAdicHodge.NormTower.Fam
variable {t}

theorem GroundTheory.PAdicHodge.NormTower.Fam.equivFrac_add (x y : t.Fam) : equivFrac t (x + y) = equivFrac t x + equivFrac t y := by sorry
