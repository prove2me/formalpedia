-- Prove2me | Theorems.hex_7e.hex_03.Thm_Formalism_L2_S_S7_ZsCovSum_muA_FD
-- name    : Formalism.L2.S.S7.ZsCovSum.muA_FD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:58:26.164145+00:00
-- url     : https://prove2.me/theorems/7e032367-ae16-537e-934a-b8074b969b41
-- title:
--   Zs Cov Sum: mu A FD
-- statement:
--   The Zs Cov Sum construction uses the mu A FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovSum.lean#L17-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovSum.lean#L17-L34

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovMeas
import Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
import Definitions.hex_8a.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaCovolume
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_4d.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  Formalism.MainNotions.LeviCoordinates
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.S.S7.ZsCovSum.muA_FD (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf] (ys : Finset I.Gf)
    (hys : Formalism.MainNotions.FundamentalDomainUnfolding.ClassReps I ys) (Dy : I.Gf → Set I.Ginf)
    (hD : ∀ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.IsFundInf I y (Formalism.MainNotions.FundamentalDomainUnfolding.muInf I) (Dy y)) :
    I.muA μf (UnfoldingVolume.FD I ys Dy) = μf I.Kset * ∑ y ∈ ys, Formalism.MainNotions.FundamentalDomainUnfolding.muInf I (Dy y) := by sorry
