-- Prove2me | Theorems.hex_98.hex_f5.Thm_P2M_Formalism_L2_SG_Pf_AlTie_asIdeal_mapPl__21bc648f8403
-- name    : P2M_Formalism_L2_SG_Pf_AlTie_asIdeal_mapPl__21bc648f8403
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:00:49.114495+00:00
-- url     : https://prove2.me/theorems/98f5af8a-469c-5210-bfcf-d0db141f7310
-- title:
--   P2 M Formalism L2 SG Pf Al Tie as Ideal map Pl  21bc648f8403: P2 M Formalism L2 SG Pf Al Tie as Ideal map Pl  21bc648f8403
-- statement:
--   The P2 M Formalism L2 SG Pf Al Tie as Ideal map Pl  21bc648f8403 construction uses the P2 M Formalism L2 SG Pf Al Tie as Ideal map Pl  21bc648f8403 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTiePl.lean#L284-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTiePl.lean#L284-L285

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting
open scoped TensorProduct

theorem P2M_Formalism_L2_SG_Pf_AlTie_asIdeal_mapPl__21bc648f8403 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] (j : F ≃+* L)
    (v : HeightOneSpectrum (𝓞 F)) : (mapPl j v).asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv j) := by sorry

alias «Formalism».«L2».«SG».«Pf».«AlTie».«asIdeal_mapPl'» := P2M_Formalism_L2_SG_Pf_AlTie_asIdeal_mapPl__21bc648f8403
