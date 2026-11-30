-- Prove2me | Theorems.hex_aa.hex_bf.Thm_GroundTheory_Global_exists_diagonal_mul_mem_localNorms
-- name    : GroundTheory.Global.exists_diagonal_mul_mem_localNorms
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:44:57.301131+00:00
-- url     : https://prove2.me/theorems/aabfaeaf-8eb4-5937-9288-7c7fa03ebebd
-- title:
--   Global: exists diagonal mul mem local Norms
-- statement:
--   The Global construction uses the exists diagonal mul mem local Norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality.lean#L29-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality.lean#L29-L59

import Mathlib
import Definitions.hex_f3.hex_f9.Def_GroundTheory_GlobalFields_FirstInequalityStatement
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_31.hex_2c.Def_GroundTheory_GlobalFields_Adele_WeakApproxUnits
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Topology
open SemiLocal IdeleNorm
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
variable (L)

theorem GroundTheory.Global.exists_diagonal_mul_mem_localNorms (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : IdeleGroup K) :
    ∃ a : Kˣ, (∀ v ∈ S, IdeleGroup.finiteProj v (IdeleGroup.diagonal K a * x) ∈
        (finiteLocalNorm L v).range) ∧
      ∀ w, IdeleGroup.infiniteProj w (IdeleGroup.diagonal K a * x) ∈
        (infiniteLocalNorm L w).range := by sorry
