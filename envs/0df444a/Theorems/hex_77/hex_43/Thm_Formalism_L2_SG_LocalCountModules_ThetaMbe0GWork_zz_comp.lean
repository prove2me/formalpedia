-- Prove2me | Theorems.hex_77.hex_43.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_zz_comp
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.zz_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:57:32.0395+00:00
-- url     : https://prove2.me/theorems/77439d94-afa3-5d9b-a50b-7eb235f3e0de
-- title:
--   Theta Mbe0 GWork: zz comp
-- statement:
--   The Theta Mbe0 GWork construction uses the zz comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/CompOfMemR.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/CompOfMemR.lean#L61-L69

import Definitions.hex_e7.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_MemSpanOfSharpG
import Definitions.hex_08.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CompOfMemR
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.zz_comp {g : SplitG M.L} (hs : M.split = some g) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (T T' : F) (a b : Fin (r + 1)) :
    g.e (HermSp.ZZplusOf M Z T T' a b) =
      ((g.e (Z a b)).1 / (g.q : F) - (if a = Fin.last r ∧ b = Fin.last r then -T / (g.q : F) else 0),
       -((g.e (Z b a)).2 / (g.q : F)) - (if a = Fin.last r ∧ b = Fin.last r then T' / (g.q : F) else 0)) := by sorry
