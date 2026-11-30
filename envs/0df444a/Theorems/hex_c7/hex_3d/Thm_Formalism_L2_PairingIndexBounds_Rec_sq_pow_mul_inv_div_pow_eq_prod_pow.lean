-- Prove2me | Theorems.hex_c7.hex_3d.Thm_Formalism_L2_PairingIndexBounds_Rec_sq_pow_mul_inv_div_pow_eq_prod_pow
-- name    : Formalism.L2.PairingIndexBounds.Rec.sq_pow_mul_inv_div_pow_eq_prod_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:24:25.552163+00:00
-- url     : https://prove2.me/theorems/c73d6521-2733-5ee3-bc70-a52741f7584b
-- title:
--   Rec: sq pow mul inv div pow eq prod pow
-- statement:
--   The Rec construction uses the sq pow mul inv div pow eq prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L70-L72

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

theorem Formalism.L2.PairingIndexBounds.Rec.sq_pow_mul_inv_div_pow_eq_prod_pow {P Q X : K} (hQ : Q ≠ 0) (e : ℕ) :
    X * (Q ^ e * Q ^ e) * ((Q / P) ^ e)⁻¹ = X * (P * Q) ^ e := by sorry
