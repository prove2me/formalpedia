-- Prove2me | Theorems.hex_a7.hex_69.Thm_Formalism_L2_DIV_Arith4S_main_rec
-- name    : Formalism.L2.DIV.Arith4S.main_rec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:10:03.274638+00:00
-- url     : https://prove2.me/theorems/a7693893-e06c-5d99-9b01-288bf89792c2
-- title:
--   Arith4 S: main rec
-- statement:
--   The Arith4 S construction uses the main rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L1820-L1843
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L1820-L1843

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Theorems.hex_64.hex_91.Thm_GZeroLogBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Arith4S
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open NumberField IsDedekindDomain
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} (L : SizeData₂ D) (Del h0 : ℕ)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}

theorem Formalism.L2.DIV.Arith4S.main_rec (hS : SizesAt L) {J : Type} [Fintype J] (eJ : J ≃ Fin (ofRecord D L Del h0).R.m)
    (δ : Code (ofRecord D L Del h0)) (Tl : ℕ) (Nc lam0 C0 ce Ch Sw C1 : ℝ)
    (H : (ofRecord D L Del h0).NumFacts δ Nc lam0 C0 ce Ch Sw C1) :
    (∑ j, ∑ ρ, (RecNums.ofNum (ofRecord D L Del h0) eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).pq j *
        (RecNums.ofNum (ofRecord D L Del h0) eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).w j ρ *
        (RecNums.ofNum (ofRecord D L Del h0) eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).logOm) ≤ 16 * szPol L ^ 4 * L.sc.b := by sorry
