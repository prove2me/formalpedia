-- Prove2me | Theorems.hex_4b.hex_7e.Thm_Formalism_L2_PairingIndexBounds_Rec_div_pow_mul_prod_pow_left
-- name    : Formalism.L2.PairingIndexBounds.Rec.div_pow_mul_prod_pow_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:24:22.360304+00:00
-- url     : https://prove2.me/theorems/4b7e3260-e966-548a-81c8-b05e321f9d88
-- title:
--   Rec: div pow mul prod pow left
-- statement:
--   The Rec construction uses the div pow mul prod pow left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L60-L61

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}

theorem Formalism.L2.PairingIndexBounds.Rec.div_pow_mul_prod_pow_left {P Q X : K} (hP : P ≠ 0) (e : ℕ) : (Q / P) ^ e * (X * (P * Q) ^ e) = X * (Q ^ e * Q ^ e) := by sorry
