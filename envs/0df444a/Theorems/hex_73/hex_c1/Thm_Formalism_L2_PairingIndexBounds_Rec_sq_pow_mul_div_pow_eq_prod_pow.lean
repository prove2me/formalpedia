-- Prove2me | Theorems.hex_73.hex_c1.Thm_Formalism_L2_PairingIndexBounds_Rec_sq_pow_mul_div_pow_eq_prod_pow
-- name    : Formalism.L2.PairingIndexBounds.Rec.sq_pow_mul_div_pow_eq_prod_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:24:36.250794+00:00
-- url     : https://prove2.me/theorems/73c14b35-56df-5363-b4f9-930256c23c14
-- title:
--   Rec: sq pow mul div pow eq prod pow
-- statement:
--   The Rec construction uses the sq pow mul div pow eq prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L67-L68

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

theorem Formalism.L2.PairingIndexBounds.Rec.sq_pow_mul_div_pow_eq_prod_pow {P Q X : K} (hP : P ≠ 0) (e : ℕ) : X * (P ^ e * P ^ e) * (Q / P) ^ e = X * (P * Q) ^ e := by sorry
