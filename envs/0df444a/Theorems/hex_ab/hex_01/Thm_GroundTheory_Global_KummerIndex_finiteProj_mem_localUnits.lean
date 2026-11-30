-- Prove2me | Theorems.hex_ab.hex_01.Thm_GroundTheory_Global_KummerIndex_finiteProj_mem_localUnits
-- name    : GroundTheory.Global.KummerIndex.finiteProj_mem_localUnits
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:45:39.744497+00:00
-- url     : https://prove2.me/theorems/ab0127e0-1835-5a26-97f9-ce71078fd2e9
-- title:
--   Kummer Index: finite Proj mem local Units
-- statement:
--   The Kummer Index construction uses the finite Proj mem local Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/PowerKernel.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/PowerKernel.lean#L23-L30

import Mathlib
import Definitions.hex_4f.hex_13.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_Places
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_12.hex_11.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh Module
  Filter IntermediateField AdeleBaseChange SemiLocal IdeleNorm
open scoped NumberField.LiesOver
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Global.KummerIndex.finiteProj_mem_localUnits {v : HeightOneSpectrum (𝓞 K)} {x : IdeleGroup K}
    (h : IdeleGroup.ord v x = 0) : IdeleGroup.finiteProj v x ∈ localUnits v := by sorry
