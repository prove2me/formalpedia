-- Prove2me | Theorems.hex_ae.hex_d2.Thm_GlobalTheory_SchwartzDecay_norm_le_mixed
-- name    : GlobalTheory.SchwartzDecay.norm_le_mixed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:47:45.281567+00:00
-- url     : https://prove2.me/theorems/aed29c31-60da-575a-865e-1d9aced2c995
-- title:
--   Schwartz Decay: norm le mixed
-- statement:
--   The Schwartz Decay construction uses the norm le mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicRapidDecayOfMemAdelicSchwartzSpace.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicRapidDecayOfMemAdelicSchwartzSpace.lean#L18-L27

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
open GlobalTheory GlobalTheory.SchwartzDecay
open NumberField.InfinitePlace.Completion
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SchwartzDecay.norm_le_mixed (x : InfiniteAdeleRing F) (v : InfinitePlace F) :
    ‖x v‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace F x‖ := by sorry
