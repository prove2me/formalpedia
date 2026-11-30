-- Prove2me | Theorems.hex_67.hex_b6.Thm_GlobalTheory_EtaleOverDirectedUnion_localRing_of_etale_over_essEtale
-- name    : GlobalTheory.EtaleOverDirectedUnion.localRing_of_etale_over_essEtale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:22:27.905489+00:00
-- url     : https://prove2.me/theorems/67b6af7f-cdbf-4568-a4b4-069b2a9f7c5f
-- title:
--   Etale Over Directed Union: local Ring of etale over ess Etale
-- statement:
--   The Etale Over Directed Union construction uses the local Ring of etale over ess Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOverDirectedUnionEssEtaleLocal.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOverDirectedUnionEssEtaleLocal.lean#L8-L20

import Mathlib
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalRingOfLocalizationStatement
import Definitions.hex_dd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinBaseChangeImageStatement
import Definitions.hex_89.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOverDirectedUnionEssEtaleLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.EtaleOverDirectedUnion

theorem GlobalTheory.EtaleOverDirectedUnion.localRing_of_etale_over_essEtale : ∀ (R S' E : Type) [CommRing R] [CommRing S'] [CommRing E] [Algebra R S'] [Algebra S' E] [Algebra R E] [IsScalarTower R S' E] [Algebra.Etale S' E], (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] S')) → ∀ (P : Ideal E) (_ : P.IsPrime), (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] Localization.AtPrime P)) := by sorry
