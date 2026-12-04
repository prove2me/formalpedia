-- Prove2me | Theorems.hex_7b.hex_f1.Thm_UpperTheory_FlipVal_vw_ge
-- name    : UpperTheory.FlipVal.vw_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:15:40.980403+00:00
-- url     : https://prove2.me/theorems/7bf1160a-4e84-5dd7-a2dd-ca4df7e728c2
-- title:
--   Flip Val: vw ge
-- statement:
--   The Flip Val construction uses the vw ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/FlipVal.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/FlipVal.lean#L11-L22

import Mathlib
import Definitions.hex_c8.hex_cb.Def_Formalism_MirabolicMackeyTheory_StatementT
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_3a.hex_5a.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsPowLocKMulInfEqOneOfLevelLeTwo
import Definitions.hex_71.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_IsIntegralCmTypeUnitaryPartMulAbsNormPow
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FlipVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.DivisionValues (vw)
open UpperTheory UpperTheory.FlipVal

theorem UpperTheory.FlipVal.vw_ge {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) {q : ℕ} (hq : q ≠ 0)
    (n : ℕ) (h : IsIntegral ℤ ((q : K) ^ n * y)) : -((n : ℤ) * vw w (q : K)) ≤ vw w y := by sorry
