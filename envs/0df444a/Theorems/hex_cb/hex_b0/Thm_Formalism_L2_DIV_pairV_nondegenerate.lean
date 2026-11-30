-- Prove2me | Theorems.hex_cb.hex_b0.Thm_Formalism_L2_DIV_pairV_nondegenerate
-- name    : Formalism.L2.DIV.pairV_nondegenerate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:30:07.941534+00:00
-- url     : https://prove2.me/theorems/cbb02be9-8382-5a38-bc3e-aba541fb9d17
-- title:
--   DIV: pair V nondegenerate
-- statement:
--   The DIV construction uses the pair V nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L53-L54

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
variable [StarRing K]

theorem Formalism.L2.DIV.pairV_nondegenerate (J : Matrix (Fin n) (Fin n) E) (hJ : IsUnit J.det) : (pairV emb lam J).Nondegenerate := by sorry
