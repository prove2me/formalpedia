-- Prove2me | Theorems.hex_62.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_relIndex_chain
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.relIndex_chain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T15:01:41.580445+00:00
-- url     : https://prove2.me/theorems/62f0507c-d91a-54f1-856d-a7948267a45a
-- title:
--   Arakelov Geometry: rel Index chain
-- statement:
--   The Arakelov Geometry construction uses the rel Index chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/RelIndexNeZeroOfMulMem.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/RelIndexNeZeroOfMulMem.lean#L33-L41

import Definitions.hex_fd.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsMPrimeFiltration
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_7e.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ChooseLePowDivFactorial
import Definitions.hex_27.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_RelIndexNeZeroOfMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial Module
variable {Ω : Type} [Field Ω] [CharZero Ω]

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.relIndex_chain {G : Type*} [AddGroup G] (H : ℕ → AddSubgroup G) (n : ℕ)
    (hle : ∀ j < n, H j ≤ H (j + 1)) :
    ∀ k ≤ n, (H 0).relIndex (H k) = ∏ j ∈ Finset.range k, (H j).relIndex (H (j + 1)) ∧ H 0 ≤ H k
  := by sorry
