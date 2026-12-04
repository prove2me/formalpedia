-- Prove2me | Theorems.hex_bd.hex_60.Thm_P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___c5374ac31e72
-- name    : P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___c5374ac31e72
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:53.442144+00:00
-- url     : https://prove2.me/theorems/bd60dc5b-33c1-5e57-8be9-830e0ae20839
-- title:
--   P2 M Ground Theory Prof Coh bock Seq kummer Seq Open compat   c5374ac31e72: P2 M Ground Theory Prof Coh bock Seq kummer Seq Open compat   c5374ac31e72
-- statement:
--   The P2 M Ground Theory Prof Coh bock Seq kummer Seq Open compat   c5374ac31e72 construction uses the P2 M Ground Theory Prof Coh bock Seq kummer Seq Open compat   c5374ac31e72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L26-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L26-L46

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
omit [IsSepClosure K Ksep]

theorem P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___c5374ac31e72 (W : Subgroup Gal(Ksep/K)) :
    ((bockSeq W n).f ⊗ₘ 𝟙 (kummerSeqOpen (K := K) (Ksep := Ksep) n W).X₂) ≫
        intMulPairing W (kummerSeqOpen (K := K) (Ksep := Ksep) n W).X₂ =
      (𝟙 (bockSeq W n).X₁ ⊗ₘ (kummerSeqOpen (K := K) (Ksep := Ksep) n W).g) ≫
        intMulPairing W (kummerSeqOpen (K := K) (Ksep := Ksep) n W).X₃ := by sorry

alias «GroundTheory».«ProfCoh».«bockSeq_kummerSeqOpen_compat₁₂» := P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___c5374ac31e72
