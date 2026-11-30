-- Prove2me | Theorems.hex_6c.hex_db.Thm_GlobalTheory_GaussCountable_isDiscreteValuationRing_localization
-- name    : GlobalTheory.GaussCountable.isDiscreteValuationRing_localization
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:42:52.288134+00:00
-- url     : https://prove2.me/theorems/6cdba118-c0da-5d3d-b343-f40d659b7898
-- title:
--   Gauss Countable: is Discrete Valuation Ring localization
-- statement:
--   The Gauss Countable construction uses the is Discrete Valuation Ring localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteDvrResidueTranscendence.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteDvrResidueTranscendence.lean#L9-L34

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_47.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrResidueTranscendence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Formalism.L2.Pj
open GlobalTheory GlobalTheory.GaussCountable

theorem GlobalTheory.GaussCountable.isDiscreteValuationRing_localization {R : Type} [CommRing R] [IsDomain R]
    [WfDvdMonoid R] (p : Ideal R) [p.IsPrime] (g : R) (hgp : Prime g)
    (hg : p = Ideal.span {g}) : IsDiscreteValuationRing (Localization.AtPrime p) := by sorry
