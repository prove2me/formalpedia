-- Prove2me | Theorems.hex_67.hex_ce.Thm_P2M_Formalism_L2_SG_Pf_MainEqClass_xflag_mapLF__a0e59d14b17e
-- name    : P2M_Formalism_L2_SG_Pf_MainEqClass_xflag_mapLF__a0e59d14b17e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:36:47.818143+00:00
-- url     : https://prove2.me/theorems/67ced8dc-aa0e-5ff2-b93a-6a3751841baf
-- title:
--   P2 M Formalism L2 SG Pf Main Eq Class xflag map LF  a0e59d14b17e: P2 M Formalism L2 SG Pf Main Eq Class xflag map LF  a0e59d14b17e
-- statement:
--   The P2 M Formalism L2 SG Pf Main Eq Class xflag map LF  a0e59d14b17e construction uses the P2 M Formalism L2 SG Pf Main Eq Class xflag map LF  a0e59d14b17e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqClass.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqClass.lean#L51-L58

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

theorem P2M_Formalism_L2_SG_Pf_MainEqClass_xflag_mapLF__a0e59d14b17e {T : E} (γ : S.V ≃ₗ[E] S.V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : LFlag S r T) (j : ℕ) :
    Xflag (mapLF γ F) j = (Xflag F j).map (γ : S.V →ₗ[E] S.V) := by sorry

alias «Formalism».«L2».«SG».«Pf».«MainEqClass».«xflag_mapLF'» := P2M_Formalism_L2_SG_Pf_MainEqClass_xflag_mapLF__a0e59d14b17e
