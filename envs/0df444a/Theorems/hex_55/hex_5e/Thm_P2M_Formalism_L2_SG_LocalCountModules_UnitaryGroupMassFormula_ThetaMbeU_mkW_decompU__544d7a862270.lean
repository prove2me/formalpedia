-- Prove2me | Theorems.hex_55.hex_5e.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_mkW_decompU__544d7a862270
-- name    : P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_mkW_decompU__544d7a862270
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:59:27.567332+00:00
-- url     : https://prove2.me/theorems/555eed6e-9eaf-5fb7-9257-53dddf7a2c31
-- title:
--   P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Theta Mbe U mk W decomp U  544d7a862270: P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Theta Mbe U mk W decomp
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Theta Mbe U mk W decomp U  544d7a862270 construction uses the P2 M Formalism L2 SG Local Count Modules Unitary Group Mass Formula Theta Mbe U mk W decomp U  544d7a862270 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryThetaVanishing/MemSpanOfSharpU.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryThetaVanishing/MemSpanOfSharpU.lean#L68-L84

import Definitions.hex_f7.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_HOmPOmPU
import Definitions.hex_0e.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_MemSpanOfSharpU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem
import Theorems.hex_c5.hex_e6.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_z_mem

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

theorem P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_mkW_decompU__544d7a862270 (f f' : Fin (r + 1) → V) (T T' : F) (hF : Formalism.MainNotions.ThinScalesBound.FrameK H f T)
    (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') (hD : IsUnit (H.Dl f f' (r + 1))) (hG : IsUnit (H.Gdet f f' T T'))
    (u : ↥(H.perp (H.X f'))) (hu : (u : V) ∈ Submodule.span E (Set.range (Sum.elim f f'))) :
    H.mkW f' u = alU H f' f T' u • H.mkW f' ⟨f' (Fin.last r), z_mem H f' T' hF'⟩ +
      (H.h u (f' (Fin.last r)) + algebraMap F E T' * alU H f' f T' u) •
        H.mkW f' ⟨omP H f' f, omP_mem H f' f (unit_swap H f f' hD)⟩ := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«UnitaryGroupMassFormula».«ThetaMbeU».«mkW_decompU'» := P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_mkW_decompU__544d7a862270
