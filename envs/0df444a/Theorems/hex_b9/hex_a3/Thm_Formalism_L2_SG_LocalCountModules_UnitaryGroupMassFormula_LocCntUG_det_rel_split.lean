-- Prove2me | Theorems.hex_b9.hex_a3.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_det_rel_split
-- name    : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.det_rel_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:29.649263+00:00
-- url     : https://prove2.me/theorems/b9a3132c-d68d-5cde-a7d2-db85412f34c2
-- title:
--   Loc Cnt UG: det rel split
-- statement:
--   The Loc Cnt UG construction uses the det rel split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DetRel.lean#L34-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/DetRel.lean#L34-L84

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

theorem Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.det_rel_split {g : SplitG M.L} (hs : M.split = some g) {r : ℕ}
    (Zh₁ Zh₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F)
    (hrel : (Zh₁.submatrix Fin.castSucc Fin.castSucc).det * Zh₂.det =
      (Zh₂.submatrix Fin.castSucc Fin.castSucc).det * Zh₁.det) :
    ((HermSp.ZZplusOf M Zh₁ T T').submatrix Fin.castSucc Fin.castSucc).det * (HermSp.ZZplusOf M Zh₂ T T').det =
      ((HermSp.ZZplusOf M Zh₂ T T').submatrix Fin.castSucc Fin.castSucc).det *
        (HermSp.ZZplusOf M Zh₁ T T').det := by sorry
