-- Prove2me | Theorems.hex_85.hex_cd.Thm_GlobalTheory_EtC_ChainsIso_chains_isZero
-- name    : GlobalTheory.EtC.ChainsIso.chains_isZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:48:41.575396+00:00
-- url     : https://prove2.me/theorems/85cd80a9-8687-5783-af4d-16da872df568
-- title:
--   Chains Iso: chains is Zero
-- statement:
--   The Chains Iso construction uses the chains is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleChainsDiscBiprodDescIsIso.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleChainsDiscBiprodDescIsIso.lean#L21-L25

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChainsDiscBiprodDescIsIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ChainsIso
variable (R : Type) [CommRing R]

theorem GlobalTheory.EtC.ChainsIso.chains_isZero (E : Spc) (i : ℤ) (hi : 0 < i) : IsZero (((chains R).obj E).X i) := by sorry
