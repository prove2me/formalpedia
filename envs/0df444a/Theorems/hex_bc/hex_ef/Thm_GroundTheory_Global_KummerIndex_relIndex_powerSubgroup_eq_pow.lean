-- Prove2me | Theorems.hex_bc.hex_ef.Thm_GroundTheory_Global_KummerIndex_relIndex_powerSubgroup_eq_pow
-- name    : GroundTheory.Global.KummerIndex.relIndex_powerSubgroup_eq_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:45:54.920564+00:00
-- url     : https://prove2.me/theorems/bcefd097-4a7f-594e-ae25-deaa1fb99d0f
-- title:
--   Kummer Index: rel Index power Subgroup eq pow
-- statement:
--   The Kummer Index construction uses the rel Index power Subgroup eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma.lean#L37-L43

import Mathlib
import Definitions.hex_12.hex_11.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerKernel
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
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
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh IdeleGroup
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K] {p : ℕ}

theorem GroundTheory.Global.KummerIndex.relIndex_powerSubgroup_eq_pow [NeZero p] [HasEnoughRootsOfUnity K p]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Set (HeightOneSpectrum (𝓞 K)))
    (hpS : ∀ v, (p : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    (powerSubgroup p (S : Set (HeightOneSpectrum (𝓞 K))) T).relIndex
        (sIdeles ((S : Set (HeightOneSpectrum (𝓞 K))) ∪ T)) =
      p ^ (2 * (S.card + Fintype.card (InfinitePlace K))) := by sorry
