-- Prove2me | Theorems.hex_d9.hex_e6.Thm_GroundTheory_PAdicHodge_NormTower_Fam_equivFrac_mul
-- name    : GroundTheory.PAdicHodge.NormTower.Fam.equivFrac_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T09:50:08.522037+00:00
-- url     : https://prove2.me/theorems/d9e6cfae-22a9-5fec-8213-0ee03b9fcc03
-- title:
--   Fam: equiv Frac mul
-- statement:
--   The Fam construction uses the equiv Frac mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsField.lean#L361-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsField.lean#L361-L362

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

theorem GroundTheory.PAdicHodge.NormTower.Fam.equivFrac_mul (x y : t.Fam) : equivFrac t (x * y) = equivFrac t x * equivFrac t y := by sorry
