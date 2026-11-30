-- Prove2me | Theorems.hex_db.hex_44.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_mem_sMod_of
-- name    : Formalism.L2.PairingIndexBounds.Rec.gh_mem_sMod_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:29:18.522917+00:00
-- url     : https://prove2.me/theorems/db445413-1b21-5a5a-8ce4-23e3a1d029f4
-- title:
--   Rec: gh mem s Mod of
-- statement:
--   The Rec construction uses the gh mem s Mod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L37-L40

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.PairingIndexBounds.Rec.gh_mem_sMod_of {k : K} {Y : Submodule R (Matrix m n K)} {r c : R} {z : Matrix m n K}
    (hz : r • z ∈ Y) (hk : k * algebraMap R K r = algebraMap R K c) : c • z ∈ sMod k Y := by sorry
