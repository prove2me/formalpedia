-- Prove2me | Theorems.hex_83.hex_95.Thm_Formalism_L2_DIV_isUnit_det_gramK
-- name    : Formalism.L2.DIV.isUnit_det_gramK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:21:41.616359+00:00
-- url     : https://prove2.me/theorems/8395f235-947a-59c3-8bdb-3390f4a3a1ca
-- title:
--   DIV: is Unit det gram K
-- statement:
--   The DIV construction uses the is Unit det gram K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L38-L41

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

theorem Formalism.L2.DIV.isUnit_det_gramK (J : Matrix (Fin n) (Fin n) E) (hJ : IsUnit J.det) (τ : ι) : IsUnit (gramK emb J τ).det := by sorry
