-- Prove2me | Theorems.hex_93.hex_6a.Thm_Formalism_L2_Col_transpose_action_inv_right
-- name    : Formalism.L2.Col.transpose_action_inv_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:03:10.501382+00:00
-- url     : https://prove2.me/theorems/936a41e3-b639-5dcd-bcc5-405442b2cfac
-- title:
--   Col: transpose action inv right
-- statement:
--   The Col construction uses the transpose action inv right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StandardDeltaIntegralCoeffs.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StandardDeltaIntegralCoeffs.lean#L123-L125

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_8d.hex_81.Def_Formalism_LocalToGlobal_Columns_MaxSlopeOrthogonalNegLog
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {K : Type} [Field K]

theorem Formalism.L2.Col.transpose_action_inv_right (g : ι → GL (Fin n) K) (F : Pol K ι n) : trAct g (trAct g⁻¹ F) = F := by sorry
