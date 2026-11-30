-- Prove2me | Theorems.hex_a1.hex_b7.Thm_GlobalTheory_T_etaleSpaceChains_mayerVietoris_shortExact
-- name    : GlobalTheory.T.etaleSpaceChains_mayerVietoris_shortExact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:55:36.837506+00:00
-- url     : https://prove2.me/theorems/a1b7ea71-e093-51be-857b-c064954dcb28
-- title:
--   T: etale Space Chains mayer Vietoris short Exact
-- statement:
--   The T construction uses the etale Space Chains mayer Vietoris short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceChainsMayerVietorisShortExactStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceChainsMayerVietorisShortExactStatement.lean#L7-L8

import Mathlib
import Definitions.hex_04.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceChainsMayerVietorisShortExact
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_1f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceChainsMayerVietorisShortExactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleSpaceChains_mayerVietoris_shortExact : ∀ (R : Type) [CommRing R] {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E), Cover2 R f g → ∃ w, (ShortComplex.mk (biprod.lift ((chains R).map (pullback.fst f g)) (-(chains R).map (pullback.snd f g))) (biprod.desc ((chains R).map f) ((chains R).map g)) w).ShortExact := by sorry
