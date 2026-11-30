-- Prove2me | Theorems.hex_c7.hex_21.Thm_GlobalTheory_SchwartzDecay_sz_nonneg
-- name    : GlobalTheory.SchwartzDecay.sz_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:37:28.217152+00:00
-- url     : https://prove2.me/theorems/c7217d40-bfef-5f68-b5fe-8ac2dbe276e6
-- title:
--   Schwartz Decay: sz nonneg
-- statement:
--   The Schwartz Decay construction uses the sz nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicRapidDecayOfMemAdelicSchwartzSpace.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicRapidDecayOfMemAdelicSchwartzSpace.lean#L35-L36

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

theorem GlobalTheory.SchwartzDecay.sz_nonneg (u : Fin N → AF F) : 0 ≤ sz u := by sorry
