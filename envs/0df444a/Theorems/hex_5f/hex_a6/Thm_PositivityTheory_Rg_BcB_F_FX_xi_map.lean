-- Prove2me | Theorems.hex_5f.hex_a6.Thm_PositivityTheory_Rg_BcB_F_FX_xi_map
-- name    : PositivityTheory.Rg.BcB.F.FX.xi_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:41.825677+00:00
-- url     : https://prove2.me/theorems/5fa64ddd-1716-51f1-b63a-4f78e79ba257
-- title:
--   FX: xi map
-- statement:
--   The FX construction uses the xi map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IsHeckeFsum.lean#L159-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IsHeckeFsum.lean#L159-L209

import Definitions.hex_61.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_InertInSec
import Definitions.hex_b0.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ValEqCard
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfSubsetCpt
import Definitions.hex_57.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IsHeckeFsum
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_UnitLemma_Desc_FieldIdem_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem PositivityTheory.Rg.BcB.F.FX.xi_map (β : Fin (n / 2) → ℂˣ) : Finset.univ.val.map (xiOf n β) = GlobalTheory.LGrp.bcParam n β := by sorry
