-- Prove2me | Theorems.hex_7a.hex_c2.Thm_Formalism_L2_Col_brp_vAdd_chiW
-- name    : Formalism.L2.Col.brp_vAdd_chiW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:51:56.018975+00:00
-- url     : https://prove2.me/theorems/7ac207a9-d8e0-5014-a8bc-d7449201395e
-- title:
--   Col: brp v Add chi W
-- statement:
--   The Col construction uses the brp v Add chi W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L131-L134

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}

theorem Formalism.L2.Col.brp_vAdd_chiW (lam : DomWeight n) (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin n) K) :
    (n : ℤ) * vAdd w (chiW K lam B) = (wsum lam * (dimW K lam : ℤ)) * vAdd w (B : Matrix (Fin n) (Fin n) K).det := by sorry
