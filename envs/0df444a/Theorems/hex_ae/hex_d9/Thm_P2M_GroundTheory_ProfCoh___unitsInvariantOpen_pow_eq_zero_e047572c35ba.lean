-- Prove2me | Theorems.hex_ae.hex_d9.Thm_P2M_GroundTheory_ProfCoh___unitsInvariantOpen_pow_eq_zero_e047572c35ba
-- name    : P2M_GroundTheory_ProfCoh___unitsInvariantOpen_pow_eq_zero_e047572c35ba
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:16:55.766615+00:00
-- url     : https://prove2.me/theorems/aed9c547-2737-5769-bd58-af1f3f70d927
-- title:
--   P2 M Ground Theory Prof Coh   units Invariant Open pow eq zero e047572c35ba: P2 M Ground Theory Prof Coh   units Invariant Open pow eq zero e047572c35ba
-- statement:
--   The P2 M Ground Theory Prof Coh   units Invariant Open pow eq zero e047572c35ba construction uses the P2 M Ground Theory Prof Coh   units Invariant Open pow eq zero e047572c35ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L143-L150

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
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]

theorem P2M_GroundTheory_ProfCoh___unitsInvariantOpen_pow_eq_zero_e047572c35ba {n : ℕ} (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K))
    (b : (fixedField W)ˣ) :
    (δ (kummerSeqOpen_shortExact (Ksep := Ksep) hn W) 0 1 rfl).hom
      ((H0Iso _).inv.hom (unitsInvariantOpen W (b ^ n))) = 0 := by sorry

alias «GroundTheory».«ProfCoh».«δ_unitsInvariantOpen_pow_eq_zero» := P2M_GroundTheory_ProfCoh___unitsInvariantOpen_pow_eq_zero_e047572c35ba
