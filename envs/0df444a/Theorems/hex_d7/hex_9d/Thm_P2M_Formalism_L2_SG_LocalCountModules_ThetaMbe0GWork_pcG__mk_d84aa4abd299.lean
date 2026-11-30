-- Prove2me | Theorems.hex_d7.hex_9d.Thm_P2M_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_pcG__mk_d84aa4abd299
-- name    : P2M_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_pcG__mk_d84aa4abd299
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:45.943138+00:00
-- url     : https://prove2.me/theorems/d79de6d4-ced1-5507-9cd9-d90640189e42
-- title:
--   P2 M Formalism L2 SG Local Count Modules Theta Mbe0 GWork pc G  mk d84aa4abd299: P2 M Formalism L2 SG Local Count Modules Theta Mbe0 GWork pc G  mk d84aa4abd299
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Theta Mbe0 GWork pc G  mk d84aa4abd299 construction uses the P2 M Formalism L2 SG Local Count Modules Theta Mbe0 GWork pc G  mk d84aa4abd299 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/GraphTransport4.lean#L89-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/GraphTransport4.lean#L89-L102

import Definitions.hex_08.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CompOfMemR
import Definitions.hex_20.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GraphTransport4
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_pcG__mk_d84aa4abd299 {g : SplitG M.L} {t : Term V M r} (hg : GoodG H g t) (u : ↥(MMsharp H t))
    (hu : (u : V) ∈ H.perp (H.X t.f')) :
    PcG' H hg (H.mkW t.f' ⟨u, hu⟩) = (lamC (H.Zhat t.f t.f') (fun a =>
        (sharpEquiv H t (unit_gramHG H hg) u (Sum.inl a) : E)),
      (sharpEquiv H t (unit_gramHG H hg) u (Sum.inl (Fin.last r)) : E) +
        algebraMap F E (g.q : F) * (sharpEquiv H t (unit_gramHG H hg) u (Sum.inr (Fin.last r)) : E)) := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«ThetaMbe0GWork».«pcG'_mk» := P2M_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_pcG__mk_d84aa4abd299
