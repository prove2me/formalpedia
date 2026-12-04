-- Prove2me | Theorems.hex_73.hex_60.Thm_Formalism_IndefR_CxPass_Sand_IsPr_unique
-- name    : Formalism.IndefR.CxPass.Sand.IsPr.unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:41.536625+00:00
-- url     : https://prove2.me/theorems/7360f6dd-7959-52fe-8bdf-24f14bb96284
-- title:
--   Is Pr: unique
-- statement:
--   The Is Pr construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassSand.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassSand.lean#L30-L40

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.Sand
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [StarRing K] {n : ℕ}

theorem Formalism.IndefR.CxPass.Sand.IsPr.unique {H : Matrix (Fin n) (Fin n) K} (hH : ∀ x, star x ⬝ᵥ H *ᵥ x = 0 → x = 0)
    {W : Submodule K (Fin n → K)} {u p p' : Fin n → K} (h : IsPr H W u p) (h' : IsPr H W u p') :
    p = p' := by sorry
