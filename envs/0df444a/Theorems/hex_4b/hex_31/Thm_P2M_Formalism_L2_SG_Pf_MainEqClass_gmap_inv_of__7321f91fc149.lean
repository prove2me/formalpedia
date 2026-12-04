-- Prove2me | Theorems.hex_4b.hex_31.Thm_P2M_Formalism_L2_SG_Pf_MainEqClass_gmap_inv_of__7321f91fc149
-- name    : P2M_Formalism_L2_SG_Pf_MainEqClass_gmap_inv_of__7321f91fc149
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:37:08.925061+00:00
-- url     : https://prove2.me/theorems/4b318e0f-30c4-52f8-b2f2-02dad8122811
-- title:
--   P2 M Formalism L2 SG Pf Main Eq Class gmap inv of  7321f91fc149: P2 M Formalism L2 SG Pf Main Eq Class gmap inv of  7321f91fc149
-- statement:
--   The P2 M Formalism L2 SG Pf Main Eq Class gmap inv of  7321f91fc149 construction uses the P2 M Formalism L2 SG Pf Main Eq Class gmap inv of  7321f91fc149 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqClass.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqClass.lean#L47-L49

import Mathlib
import Definitions.hex_03.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqSteps
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_39.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqClass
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.Pf.MainEqCut
  Formalism.L2.SG.Pf.MainEqSteps
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MainEqClass
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_MainEqClass_gmap_inv_of__7321f91fc149 {a : S.V ≃ₗ[E] S.V} {L L' : Submodule (𝓞 E) S.V} (h : Formalism.HermitianLatticesTheory.gmap a L' = L) :
    Formalism.HermitianLatticesTheory.gmap a⁻¹ L = L' := by sorry

alias «Formalism».«L2».«SG».«Pf».«MainEqClass».«gmap_inv_of'» := P2M_Formalism_L2_SG_Pf_MainEqClass_gmap_inv_of__7321f91fc149
