-- Prove2me | Theorems.hex_6e.hex_ce.Thm_Formalism_L2_Col_nz_prod_zpow
-- name    : Formalism.L2.Col.nz_prod_zpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:17.368337+00:00
-- url     : https://prove2.me/theorems/6ece4442-b76d-50d1-a4e7-5f91cc6a283d
-- title:
--   Col: nz prod zpow
-- statement:
--   The Col construction uses the nz prod zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L204-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean#L204-L207

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.nz_prod_zpow (u : K) (hu : u ≠ 0) (f : ι → ℤ) (S : Finset ι) : ∏ τ ∈ S, u ^ f τ = u ^ ∑ τ ∈ S, f τ := by sorry
