-- Prove2me | Theorems.hex_61.hex_00.Thm_Formalism_L2_Col_qth_bound
-- name    : Formalism.L2.Col.qth_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T17:42:41.903744+00:00
-- url     : https://prove2.me/theorems/610091ef-71a3-5cc9-ad06-02b061bfee95
-- title:
--   Col: qth bound
-- statement:
--   The Col construction uses the qth bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthExistsBound.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthExistsBound.lean#L37-L40

import Definitions.hex_06.hex_6a.Def_Formalism_LocalToGlobal_Columns_TwQLevU
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))

theorem Formalism.L2.Col.qth_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) E) : ∃ a : ℕ, ∀ i j, P.valuation E (M i j) ≤ WithZero.exp (a : ℤ) := by sorry
