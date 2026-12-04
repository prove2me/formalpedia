-- Prove2me | Theorems.hex_b9.hex_04.Thm_P2M_GroundTheory_ProfCoh_cohomologyMap_cupPairing_zmodMul___f1b5b5f9fb75
-- name    : P2M_GroundTheory_ProfCoh_cohomologyMap_cupPairing_zmodMul___f1b5b5f9fb75
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:30.78727+00:00
-- url     : https://prove2.me/theorems/b904f629-7f66-5962-a969-ed11355afe37
-- title:
--   P2 M Ground Theory Prof Coh cohomology Map cup Pairing zmod Mul   f1b5b5f9fb75: P2 M Ground Theory Prof Coh cohomology Map cup Pairing zmod Mul   f1b5b5f9fb75
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Map cup Pairing zmod Mul   f1b5b5f9fb75 construction uses the P2 M Ground Theory Prof Coh cohomology Map cup Pairing zmod Mul   f1b5b5f9fb75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L80-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L80-L101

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

theorem P2M_GroundTheory_ProfCoh_cohomologyMap_cupPairing_zmodMul___f1b5b5f9fb75 (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K))
    (x : cohomology (zmodRep.{0} W n) 1)
    (y : cohomology (Rep.res W.subtype (galUnits.{0} K Ksep)) 0) :
    (cohomologyMap (kummerSeqOpen (K := K) (Ksep := Ksep) n W).f 2).hom
        (cupPairing (zmodMulPairing n (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n))
          (nsmul_res_galRootsOfUnity_eq_zero hn W)) (show 1 + 1 = 2 from rfl) x
          ((δ (kummerSeqOpen_shortExact hn W) 0 1 rfl).hom y)) =
      cupPairing (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep))) (show 2 + 0 = 2 from rfl)
        ((δ (bockSeq_shortExact W n (ne_zero_of_natCast_ne_zero' hn)) 1 2 rfl).hom x) y := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyMap_cupPairing_zmodMul_δ» := P2M_GroundTheory_ProfCoh_cohomologyMap_cupPairing_zmodMul___f1b5b5f9fb75
