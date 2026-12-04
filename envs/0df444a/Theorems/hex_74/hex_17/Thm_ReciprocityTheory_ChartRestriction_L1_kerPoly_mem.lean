-- Prove2me | Theorems.hex_74.hex_17.Thm_ReciprocityTheory_ChartRestriction_L1_kerPoly_mem
-- name    : ReciprocityTheory.ChartRestriction.L1.kerPoly_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:18:43.177288+00:00
-- url     : https://prove2.me/theorems/74173dba-e543-4a5a-829c-474c3c6a0333
-- title:
--   L1: ker Poly mem
-- statement:
--   The L1 construction uses the ker Poly mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedKerPoly.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedKerPoly.lean#L19-L31

import Mathlib
import Definitions.hex_69.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedSeries
import Definitions.hex_65.hex_03.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedProj
import Definitions.hex_6b.hex_5a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedSqrt
import Definitions.hex_fe.hex_ec.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedKerPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1

theorem ReciprocityTheory.ChartRestriction.L1.kerPoly_mem (L : PeriodPair) (α : ℂ) (T : Finset ℂ) (hα : α ≠ 0) (hs : MulStable L α)
    (hT : IsHalfReps L α T) (k : Subfield ℂ) (h2 : L.g₂ ∈ k) (h3 : L.g₃ ∈ k) (hk : α ∈ k) :
    ∀ i, (rootPoly (xsOf L T)).coeff i ∈ k := by sorry
