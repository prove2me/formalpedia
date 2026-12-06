-- Prove2me | Theorems.hex_b0.hex_91.Thm_Formalism_L2_Col_qbF_d_int
-- name    : Formalism.L2.Col.qbF_d_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:35:02.662352+00:00
-- url     : https://prove2.me/theorems/b0919cc3-003d-5e57-9072-8c3d3c1874d9
-- title:
--   Col: qb F d int
-- statement:
--   The Col construction uses the qb F d int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQBOpen.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQBOpen.lean#L128-L130

import Definitions.hex_ce.hex_f7.Def_Formalism_LocalToGlobal_Columns_TwQBridge
import Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev
import Definitions.hex_16.hex_9e.Def_Formalism_LocalToGlobal_Columns_TwQBOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
  (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {Q : Finset (Pl E)} (Θ : LevQFam E K n Q)
  (hQ : ∀ P : Q, conjPrime₂ P.1 ≠ P.1) (hΘ : ThetaOpen Θ)

theorem Formalism.L2.Col.qbF_d_int (P : Q) : qbF hc hQ P (qbD hc Θ hQ hΘ P) ∈ (qv F P.1).adicCompletionIntegers F := by sorry
