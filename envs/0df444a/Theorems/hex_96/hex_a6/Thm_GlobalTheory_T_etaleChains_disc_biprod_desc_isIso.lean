-- Prove2me | Theorems.hex_96.hex_a6.Thm_GlobalTheory_T_etaleChains_disc_biprod_desc_isIso
-- name    : GlobalTheory.T.etaleChains_disc_biprod_desc_isIso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:54:35.181746+00:00
-- url     : https://prove2.me/theorems/96a6e630-857c-586a-84c3-1c0632c39c55
-- title:
--   T: etale Chains disc biprod desc is Iso
-- statement:
--   The T construction uses the etale Chains disc biprod desc is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleChainsDiscBiprodDescIsIsoStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleChainsDiscBiprodDescIsIsoStatement.lean#L8-L9

import Mathlib
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChainsDiscBiprodDescIsIso
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChainsDiscBiprodDescIsIsoStatement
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

theorem GlobalTheory.T.etaleChains_disc_biprod_desc_isIso : ∀ (R : Type) [CommRing R] {P₁ P₂ Q : PSh} (f₁ : P₁ ⟶ Q) (f₂ : P₂ ⟶ Q), IsIso (biprod.desc ((free R).map f₁) ((free R).map f₂)) → IsIso (biprod.desc ((chains R).map (disc.map f₁)) ((chains R).map (disc.map f₂))) := by sorry
