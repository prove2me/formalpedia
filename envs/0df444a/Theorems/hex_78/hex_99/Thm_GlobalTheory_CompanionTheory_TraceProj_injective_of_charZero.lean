-- Prove2me | Theorems.hex_78.hex_99.Thm_GlobalTheory_CompanionTheory_TraceProj_injective_of_charZero
-- name    : GlobalTheory.CompanionTheory.TraceProj.injective_of_charZero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:54.446934+00:00
-- url     : https://prove2.me/theorems/7899878c-fb26-41c9-a319-73bb24c83a46
-- title:
--   Trace Proj: injective of char Zero
-- statement:
--   The Trace Proj construction uses the injective of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorFieldEmbedding.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorFieldEmbedding.lean#L7-L14

import Mathlib
import Definitions.hex_de.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorFieldEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceProj

theorem GlobalTheory.CompanionTheory.TraceProj.injective_of_charZero (E : Type) [Field E] [NumberField E] (K : Type) [Field K] [CharZero K]
    (σ : 𝓞 E →+* K) : Function.Injective σ := by sorry
