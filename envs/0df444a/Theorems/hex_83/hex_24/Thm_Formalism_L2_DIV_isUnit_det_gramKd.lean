-- Prove2me | Theorems.hex_83.hex_24.Thm_Formalism_L2_DIV_isUnit_det_gramKd
-- name    : Formalism.L2.DIV.isUnit_det_gramKd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:20.666058+00:00
-- url     : https://prove2.me/theorems/8324494f-b77a-4dc2-a79a-cfc45fb1c082
-- title:
--   DIV: is Unit det gram Kd
-- statement:
--   The DIV construction uses the is Unit det gram Kd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L44-L49

import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n)
omit [NumberField E] [NumberField K] [Fintype ι]

theorem Formalism.L2.DIV.isUnit_det_gramKd (J : Matrix (Fin n) (Fin n) E) (hJ : IsUnit J.det) (τ : ι) : IsUnit (gramKd emb J τ).det := by sorry
