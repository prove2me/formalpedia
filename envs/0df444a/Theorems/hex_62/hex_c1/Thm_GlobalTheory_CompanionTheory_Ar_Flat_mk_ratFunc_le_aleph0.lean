-- Prove2me | Theorems.hex_62.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mk_ratFunc_le_aleph0
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.mk_ratFunc_le_aleph0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:04:13.686624+00:00
-- url     : https://prove2.me/theorems/62c1864a-1239-4fe5-b758-e47e0f4f0c03
-- title:
--   Flat: mk rat Func le aleph0
-- statement:
--   The Flat construction uses the mk rat Func le aleph0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L14-L24

import Mathlib
import Definitions.hex_9b.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ExtensionEmbeddings_ExtEmb
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Cardinal Polynomial IntermediateField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.mk_ratFunc_le_aleph0 (F : Type) [Field F] (hF : Cardinal.mk F ≤ Cardinal.aleph0) :
    Cardinal.mk (RatFunc F) ≤ Cardinal.aleph0 := by sorry
