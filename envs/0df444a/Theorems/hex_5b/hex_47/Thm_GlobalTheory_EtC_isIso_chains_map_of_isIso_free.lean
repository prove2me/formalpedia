-- Prove2me | Theorems.hex_5b.hex_47.Thm_GlobalTheory_EtC_isIso_chains_map_of_isIso_free
-- name    : GlobalTheory.EtC.isIso_chains_map_of_isIso_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:16:45.478584+00:00
-- url     : https://prove2.me/theorems/5b475a57-bae4-581b-b121-3d410a51eeec
-- title:
--   Et C: is Iso chains map of is Iso free
-- statement:
--   The Et C construction uses the is Iso chains map of is Iso free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsIsoOfFreeIso.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsIsoOfFreeIso.lean#L7-L19

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_0f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsoOfFreeIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.EtC.isIso_chains_map_of_isIso_free (R : Type) [CommRing R] {E E' : Spc} (f : E ⟶ E')
    (h : ∀ n, IsIso ((free R).map (f.app n))) : IsIso ((chains R).map f) := by sorry
