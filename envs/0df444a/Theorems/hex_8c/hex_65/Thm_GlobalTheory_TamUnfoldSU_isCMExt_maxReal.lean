-- Prove2me | Theorems.hex_8c.hex_65.Thm_GlobalTheory_TamUnfoldSU_isCMExt_maxReal
-- name    : GlobalTheory.TamUnfoldSU.isCMExt_maxReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:03.66713+00:00
-- url     : https://prove2.me/theorems/8c65b24b-4b02-5574-a3c4-03527cd6db96
-- title:
--   Tam Unfold SU: is CMExt max Real
-- statement:
--   The Tam Unfold SU construction uses the is CMExt max Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TamagawaSpecialUnitaryOfSu.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TamagawaSpecialUnitaryOfSu.lean#L18-L21

import Mathlib
import Definitions.hex_9c.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaNumberSU_2513f84e348263d7
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_50.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVolumeEqLocalFactorStatement
import Definitions.hex_2e.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndexStatement
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryTamagawaMeasureStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueInfEmb
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaSpecialUnitaryOfSu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamUnfoldSU

theorem GlobalTheory.TamUnfoldSU.isCMExt_maxReal (E : Type) [Field E] [NumberField E] [IsCMField E] :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt (maximalRealSubfield E) E (IsCMField.complexConj E).toAlgHom := by sorry
