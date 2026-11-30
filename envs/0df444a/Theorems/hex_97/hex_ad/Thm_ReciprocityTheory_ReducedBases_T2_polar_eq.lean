-- Prove2me | Theorems.hex_97.hex_ad.Thm_ReciprocityTheory_ReducedBases_T2_polar_eq
-- name    : ReciprocityTheory.ReducedBases.T2.polar_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:22:18.775342+00:00
-- url     : https://prove2.me/theorems/97addffc-6502-4a54-b98f-6b36d3de90a6
-- title:
--   T2: polar eq
-- statement:
--   The T2 construction uses the polar eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReducedBases/TBInjective.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReducedBases/TBInjective.lean#L88-L93

import Definitions.hex_cc.hex_3c.Def_ReciprocityTheory_ReducedBases_GsInnerBOfLt
import Definitions.hex_45.hex_df.Def_ReciprocityTheory_ReducedBases_LatDefs
import Definitions.hex_5a.hex_1b.Def_ReciprocityTheory_ReducedBases_TBInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ReducedBases ReciprocityTheory.ReducedBases.T2
open Finset InnerProductSpace Matrix
variable {d : ℕ}

theorem ReciprocityTheory.ReducedBases.T2.polar_eq (A B : Matrix (Fin d) (Fin d) ℝ) (hAB : A = Bᴴ * B) (x y : Fin d → ℤ) :
    polar A x y = ⟪fB B x, fB B y⟫_ℝ := by sorry
