-- Prove2me | Theorems.hex_b5.hex_d2.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_rel_smul_corner
-- name    : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.rel_smul_corner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:32:47.75013+00:00
-- url     : https://prove2.me/theorems/b5d22385-6c5a-59ee-a232-a35f72ec59e6
-- title:
--   Loc Cnt UG: rel smul corner
-- statement:
--   The Loc Cnt UG construction uses the rel smul corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DetRel.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DetRel.lean#L13-L23

import Definitions.hex_af.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_HSmulSubRight
import Definitions.hex_a5.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DetRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E}

theorem Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.rel_smul_corner {R : Type} [CommRing R] {r : ℕ} (B₁ B₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (s c : R) (hrel : (B₁.submatrix Fin.castSucc Fin.castSucc).det * B₂.det =
      (B₂.submatrix Fin.castSucc Fin.castSucc).det * B₁.det) :
    ((s • B₁ + cornerM r c).submatrix Fin.castSucc Fin.castSucc).det * (s • B₂ + cornerM r c).det =
      ((s • B₂ + cornerM r c).submatrix Fin.castSucc Fin.castSucc).det * (s • B₁ + cornerM r c).det := by sorry
