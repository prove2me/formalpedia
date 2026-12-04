-- Prove2me | Theorems.hex_5b.hex_95.Thm_PositivityTheory_Rg_BcN_F2_LocOpPf_finsum_quot_le
-- name    : PositivityTheory.Rg.BcN.F2.LocOpPf.finsum_quot_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:46:34.421486+00:00
-- url     : https://prove2.me/theorems/5b95dd65-ad61-5d29-8286-b1320fda0f11
-- title:
--   Loc Op Pf: finsum quot le
-- statement:
--   The Loc Op Pf construction uses the finsum quot le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalOperatorSums/FinsumQuotLe.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalOperatorSums/FinsumQuotLe.lean#L10-L14

import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_18.hex_55.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_QuotientOutRightInvariant
import Definitions.hex_af.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalOperatorSums_FinsumQuotLe
import Theorems.hex_ad.hex_77.Thm_UpperTheory_Reformulated_B_P6_r20a_PositivityTheory_Rg_BcN_F2_LocOpPf_finsum_quot_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcN PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcN.F2.LocOpPf

theorem PositivityTheory.Rg.BcN.F2.LocOpPf.finsum_quot_le {H : Type} [Group H] {S T : Subgroup H} (hST : S ≤ T) (u : H → ℂ)
    (hu : ∀ x, ∀ t ∈ T, u (x * t) = u x) (hrel : S.relIndex T ≠ 0)
    (hfin : (Function.support fun q : H ⧸ S => u q.out).Finite) :
    ∑ᶠ q : H ⧸ S, u q.out = (S.relIndex T : ℂ) * ∑ᶠ q : H ⧸ T, u q.out := by sorry
