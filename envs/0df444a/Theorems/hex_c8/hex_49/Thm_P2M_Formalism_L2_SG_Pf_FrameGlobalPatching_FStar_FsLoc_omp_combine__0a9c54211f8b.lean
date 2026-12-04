-- Prove2me | Theorems.hex_c8.hex_49.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_omp_combine__0a9c54211f8b
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_omp_combine__0a9c54211f8b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:18:23.839363+00:00
-- url     : https://prove2.me/theorems/c849b05f-8287-564a-8e1c-8fa7ab547a29
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Fs Loc omp combine  0a9c54211f8b: P2 M Formalism L2 SG Pf Frame Global Patching FStar Fs Loc omp combine  0a9c54211f8b
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Fs Loc omp combine  0a9c54211f8b construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Fs Loc omp combine  0a9c54211f8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarIdentPf.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarIdentPf.lean#L73-L78

import Mathlib
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_5e.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGenLoc
import Definitions.hex_f1.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfE
import Definitions.hex_03.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarIdentPf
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLoc
variable {D : D7} (Zd : LocDat D) (p : PlF D)

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_omp_combine__0a9c54211f8b (f g1 g2 : Fin (D.R.rS + 1) → (VS D).V) (P K : (D.s.atP p).Ep) :
    (P * (D.s.atP p).ιE (GDl f g2 (D.R.rS + 1))) • (K • baseChange₂ D p (Gom' f g1)) -
      (P * (D.s.atP p).ιE (GDl f g1 (D.R.rS + 1))) • (K • baseChange₂ D p (Gom' f g2)) =
    (P * K) • baseChange₂ D p (GDl f g2 (D.R.rS + 1) • Gom' f g1 - GDl f g1 (D.R.rS + 1) • Gom' f g2) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«FsLoc».«omp_combine'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_omp_combine__0a9c54211f8b
