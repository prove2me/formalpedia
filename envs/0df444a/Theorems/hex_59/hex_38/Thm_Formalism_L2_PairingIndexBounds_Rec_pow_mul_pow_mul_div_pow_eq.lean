-- Prove2me | Theorems.hex_59.hex_38.Thm_Formalism_L2_PairingIndexBounds_Rec_pow_mul_pow_mul_div_pow_eq
-- name    : Formalism.L2.PairingIndexBounds.Rec.pow_mul_pow_mul_div_pow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:24:23.685643+00:00
-- url     : https://prove2.me/theorems/59380d3a-177c-5548-8fde-4af734f8af10
-- title:
--   Rec: pow mul pow mul div pow eq
-- statement:
--   The Rec construction uses the pow mul pow mul div pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L74-L75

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

theorem Formalism.L2.PairingIndexBounds.Rec.pow_mul_pow_mul_div_pow_eq {P Q : K} (hP : P ≠ 0) (e : ℕ) : P ^ e * P ^ e * (Q / P) ^ e = (P * Q) ^ e := by sorry
