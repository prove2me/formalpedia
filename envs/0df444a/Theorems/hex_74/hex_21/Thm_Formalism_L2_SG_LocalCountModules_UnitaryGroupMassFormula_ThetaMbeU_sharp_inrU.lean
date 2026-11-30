-- Prove2me | Theorems.hex_74.hex_21.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_sharp_inrU
-- name    : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.sharp_inrU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:57:38.972183+00:00
-- url     : https://prove2.me/theorems/7421df74-09f4-5685-89f6-75dd860db0c0
-- title:
--   Theta Mbe U: sharp inr U
-- statement:
--   The Theta Mbe U construction uses the sharp inr U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryThetaVanishing/MemSpanOfSharpU.lean#L160-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryThetaVanishing/MemSpanOfSharpU.lean#L160-L162

import Definitions.hex_f7.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_HOmPOmPU
import Definitions.hex_0e.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_MemSpanOfSharpU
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.sharp_inrU {t : Term V M r} (hg : GoodU H t) (u : ↥(MMsharp H t)) (b : Fin (r + 1)) :
    (sharpEquiv H t (unit_gramHU H hg) u (Sum.inr b) : E) = H.h u (t.f' b) := by sorry
