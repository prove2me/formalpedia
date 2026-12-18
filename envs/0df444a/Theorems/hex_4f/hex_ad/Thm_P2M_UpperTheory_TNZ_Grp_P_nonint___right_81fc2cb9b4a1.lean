-- Prove2me | Theorems.hex_4f.hex_ad.Thm_P2M_UpperTheory_TNZ_Grp_P_nonint___right_81fc2cb9b4a1
-- name    : P2M_UpperTheory_TNZ_Grp_P_nonint___right_81fc2cb9b4a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:16:45.991565+00:00
-- url     : https://prove2.me/theorems/4fade2a6-3ef0-51c3-888a-6c727c6b68dd
-- title:
--   P2 M Upper Theory TNZ Grp P nonint   right 81fc2cb9b4a1: P2 M Upper Theory TNZ Grp P nonint   right 81fc2cb9b4a1
-- statement:
--   The P2 M Upper Theory TNZ Grp P nonint   right 81fc2cb9b4a1 construction uses the P2 M Upper Theory TNZ Grp P nonint   right 81fc2cb9b4a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L181-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L181-L195

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_67.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PNonint
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_ChooseForms_single
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_NewPrime_IsChar_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_nonint

theorem P2M_UpperTheory_TNZ_Grp_P_nonint___right_81fc2cb9b4a1 {n : ℕ} (G : Grp k n) (g : GL (Fin n) k) (p : Fin n) (u : Fin n → k)
    (hg : (g : Matrix (Fin n) (Fin n) k) = 1 + vecMulVec u (Pi.single p 1)) (a : Fin G.s) :
    G.Δ a g = if G.bl p ≤ a then 1 + u p else 1 := by sorry

alias «UpperTheory».«TNZ».«Grp».«P_nonint».«Δ_right» := P2M_UpperTheory_TNZ_Grp_P_nonint___right_81fc2cb9b4a1
