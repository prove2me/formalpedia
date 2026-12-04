-- Prove2me | Theorems.hex_bc.hex_f1.Thm_P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___d651c53dd9c7
-- name    : P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___d651c53dd9c7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:54.379936+00:00
-- url     : https://prove2.me/theorems/bcf145cb-4fe7-59e7-9505-e0245cea723b
-- title:
--   P2 M Ground Theory Prof Coh bock Seq kummer Seq Open compat   d651c53dd9c7: P2 M Ground Theory Prof Coh bock Seq kummer Seq Open compat   d651c53dd9c7
-- statement:
--   The P2 M Ground Theory Prof Coh bock Seq kummer Seq Open compat   d651c53dd9c7 construction uses the P2 M Ground Theory Prof Coh bock Seq kummer Seq Open compat   d651c53dd9c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L48-L68

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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

theorem P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___d651c53dd9c7 (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K)) :
    (𝟙 (bockSeq W n).X₂ ⊗ₘ (kummerSeqOpen (K := K) (Ksep := Ksep) n W).f) ≫
        intMulPairing W (kummerSeqOpen (K := K) (Ksep := Ksep) n W).X₂ =
      ((bockSeq W n).g ⊗ₘ 𝟙 (kummerSeqOpen (K := K) (Ksep := Ksep) n W).X₁) ≫
        (zmodMulPairing n (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n))
          (nsmul_res_galRootsOfUnity_eq_zero hn W) ≫ (kummerSeqOpen (K := K) (Ksep := Ksep) n W).f) := by sorry

alias «GroundTheory».«ProfCoh».«bockSeq_kummerSeqOpen_compat₂₃» := P2M_GroundTheory_ProfCoh_bockSeq_kummerSeqOpen_compat___d651c53dd9c7
