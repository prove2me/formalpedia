-- Prove2me | Theorems.hex_a8.hex_56.Thm_GlobalTheory_ClassRank_card_ssIdx_lamAt
-- name    : GlobalTheory.ClassRank.card_ssIdx_lamAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T04:51:57.033798+00:00
-- url     : https://prove2.me/theorems/a8560ff6-33d0-5949-881f-f21b5d017517
-- title:
--   Class Rank: card ss Idx lam At
-- statement:
--   The Class Rank construction uses the card ss Idx lam At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroOfSetting.lean#L110-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroOfSetting.lean#L110-L124

import Mathlib
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_91.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRepsSurjective
import Definitions.hex_c0.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_DuCount
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_3a.hex_fc.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsRec
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.L2.G.Model
noncomputable section
open GlobalTheory GlobalTheory.ClassRank

theorem GlobalTheory.ClassRank.card_ssIdx_lamAt {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hdom : IsDominant lam0) (s : Fin n') :
    Nat.card (ssIdx (m + 1) (m + 1) (nuOf (lamAt lam0 s))) = Nat.card (ssIdx (m + 1) (m + 1) (nuOf (lam0 s))) := by sorry
