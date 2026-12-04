-- Prove2me | Theorems.hex_7c.hex_8b.Thm_UpperTheory_FlipVal_vw_nat_nonneg
-- name    : UpperTheory.FlipVal.vw_nat_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:55:33.902819+00:00
-- url     : https://prove2.me/theorems/7c8ba501-dc39-5fa6-b0ac-65fd1989859a
-- title:
--   Flip Val: vw nat nonneg
-- statement:
--   The Flip Val construction uses the vw nat nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/FlipVal.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/FlipVal.lean#L24-L26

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

theorem UpperTheory.FlipVal.vw_nat_nonneg {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (q : ℕ) : 0 ≤ vw w (q : K) := by sorry
