-- Prove2me | Theorems.hex_c1.hex_ab.Thm_LateralTheory_EtaleTrace_GenEtaleRing_ring_gen_etale
-- name    : LateralTheory.EtaleTrace.GenEtaleRing.ring_gen_etale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:13.137137+00:00
-- url     : https://prove2.me/theorems/c1ab13e0-a6d3-4799-ae06-f51001d7e635
-- title:
--   Gen Etale Ring: ring gen etale
-- statement:
--   The Gen Etale Ring construction uses the ring gen etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenEtalePf.lean#L5-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenEtalePf.lean#L5-L31

import Definitions.hex_4e.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_FibrePf
import Definitions.hex_de.hex_b2.Def_Development_EtaleCohomology_EtaleTrace_GenEtalePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.GenEtaleRing

theorem LateralTheory.EtaleTrace.GenEtaleRing.ring_gen_etale (A B : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]
    [Algebra.IsEtaleAt A (⊥ : Ideal B)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (A' B' : Type) [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra B B']
      [Algebra A' B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'],
      IsLocalization.Away a A' → IsLocalization.Away (algebraMap A B a) B' → Algebra.Etale A' B' := by sorry
