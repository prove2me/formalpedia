-- Prove2me | Theorems.hex_ae.hex_1c.Thm_GlobalTheory_AfeLocTr_exists_gen
-- name    : GlobalTheory.AfeLocTr.exists_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:59:27.185055+00:00
-- url     : https://prove2.me/theorems/ae1ceec6-eba4-51dc-9837-06f2519b0548
-- title:
--   Afe Loc Tr: exists gen
-- statement:
--   The Afe Loc Tr construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AfIsoEqZeroIff.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AfIsoEqZeroIff.lean#L25-L34

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AfIsoEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AfeLocTr
open HeightOneSpectrum

theorem GlobalTheory.AfeLocTr.exists_gen {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) :
    ∃ h : ℕ, 0 < h ∧ ∃ α : 𝓞 E, Ideal.span {α} = P.asIdeal ^ h := by sorry
