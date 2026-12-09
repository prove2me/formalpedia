-- Prove2me | Theorems.hex_a1.hex_b2.Thm_Formalism_L2_DIV_error_bound_closed_numbers
-- name    : Formalism.L2.DIV.error_bound_closed_numbers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:46:49.430504+00:00
-- url     : https://prove2.me/theorems/a1b2b485-7942-5384-aeb8-efda61130074
-- title:
--   DIV: error bound closed numbers
-- statement:
--   The DIV construction uses the error bound closed numbers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L170-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L170-L200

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
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg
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
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} (Nd : NumDatum) {eJz : A3.fam3.base3.J ≃ Fin Nd.R.m} (Nc : ℝ)
  {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}

theorem Formalism.L2.DIV.error_bound_closed_numbers (hZ : ClosedScale3 A3 Nd eJz Nc Zsc) (eJ : A3.fam3.base3.J ≃ Fin Nd.R.m) (δ : Code Nd) (Tl : ℕ)
    (lam0 C0 ce Ch Sw C1 : ℝ) (H : Nd.NumFacts δ Nc lam0 C0 ce Ch Sw C1) (Zs : DefSub A3.fam3.amb3) (C CH : ℝ) (hC : 0 ≤ C) (bd : A3.fam3.base3.J → ℝ) (dg s : ℕ)
    (c13 cG cD : ℝ) (hbd : ∀ j, bd j ≤ c13 * Nd.unitE Nc)
    (hLam : lam0 + Real.log (s : ℝ) ≤ cG * ((Nd.R.m : ℝ) * Nd.unitE Nc))
    (hdg : Real.log (dg : ℝ) + Real.log (s : ℝ) ≤ cD * Nd.unitE Nc) (hce : C + cG + C + (c13 + cD) + 1 ≤ ce) :
    (Nd.R.m : ℝ) * (C * (Zsc Zs).l3u) +
        lgDef (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H) s +
        (∑ j, (((Zsc Zs).num C CH).E1 j + etaSumBound bd dg s j)) + 1 ≤
      (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).errB := by sorry
