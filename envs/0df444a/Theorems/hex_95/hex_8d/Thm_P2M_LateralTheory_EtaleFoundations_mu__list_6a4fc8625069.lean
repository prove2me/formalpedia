-- Prove2me | Theorems.hex_95.hex_8d.Thm_P2M_LateralTheory_EtaleFoundations_mu__list_6a4fc8625069
-- name    : P2M_LateralTheory_EtaleFoundations_mu__list_6a4fc8625069
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:27.966572+00:00
-- url     : https://prove2.me/theorems/958d29de-6335-50bd-bf7b-8fdb3ef5ba9a
-- title:
--   P2 M Lateral Theory Etale Foundations mu  list 6a4fc8625069: P2 M Lateral Theory Etale Foundations mu  list 6a4fc8625069
-- statement:
--   The P2 M Lateral Theory Etale Foundations mu  list 6a4fc8625069 construction uses the P2 M Lateral Theory Etale Foundations mu  list 6a4fc8625069 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistQuotientOfLocalCriterionAn.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistQuotientOfLocalCriterionAn.lean#L50-L57

import Definitions.hex_97.hex_90.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotien
import Definitions.hex_a9.hex_8d.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfLocalCriterionAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem P2M_LateralTheory_EtaleFoundations_mu__list_6a4fc8625069 (q : ℕ) (A : CommRingCat.{0}) (l : List (Prim q A)) (hl : (l.map fun ζ => ζ.1).prod = 1) :
    (l.map fun ζ => ((muτ q).app A).hom (twGenR A ζ)).sum = 0 := by sorry

alias «LateralTheory».«EtaleFoundations».«muτ_list» := P2M_LateralTheory_EtaleFoundations_mu__list_6a4fc8625069
