-- Prove2me | Theorems.hex_99.hex_b2.Thm_GlobalTheory_Henselisation_eval_derivative_scaleRoots_mul
-- name    : GlobalTheory.Henselisation.eval_derivative_scaleRoots_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:07:06.771726+00:00
-- url     : https://prove2.me/theorems/99b2c8d0-30eb-5a61-bf4b-f1dedbf76f7b
-- title:
--   Henselisation: eval derivative scale Roots mul
-- statement:
--   The Henselisation construction uses the eval derivative scale Roots mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianLocalRingHens.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselianLocalRingHens.lean#L14-L29

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOfStatement
import Definitions.hex_97.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationInjectiveOfNbhdStatement
import Definitions.hex_06.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeIsRootOfSimpleRootPointedEtaleNbhdStatement
import Definitions.hex_29.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointedEtaleNeighbourhoodLocalRingIsDirectedStatement
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationAlgebraMapStatement
import Definitions.hex_f8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealPointedEtaleNeighbourhooStatement
import Definitions.hex_58.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation Polynomial
open GlobalTheory GlobalTheory.Henselisation

theorem GlobalTheory.Henselisation.eval_derivative_scaleRoots_mul {S : Type*} [CommRing S] (p : S[X]) (s x : S) :
    (derivative (p.scaleRoots s)).eval (s * x) = s ^ (p.natDegree - 1) * (derivative p).eval x := by sorry
