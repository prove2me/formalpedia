-- Prove2me | Theorems.hex_53.hex_40.Thm_Formalism_L2_Col_prod_mem_prod_sub
-- name    : Formalism.L2.Col.prod_mem_prod_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:12:29.557335+00:00
-- url     : https://prove2.me/theorems/534080b9-dbe9-4ed5-be7b-f960ea243e58
-- title:
--   Col: prod mem prod sub
-- statement:
--   The Col construction uses the prod mem prod sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L467-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L467-L478

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.prod_mem_prod_sub {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] {κ : Type} (t : Finset κ)
    (M : κ → Submodule R A) (x : κ → A) (h : ∀ i ∈ t, x i ∈ M i) : ∏ i ∈ t, x i ∈ ∏ i ∈ t, M i := by sorry
