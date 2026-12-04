-- Prove2me | Theorems.hex_cd.hex_6a.Thm_GlobalTheory_IdealTransport_transport
-- name    : GlobalTheory.IdealTransport.transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:02:25.114812+00:00
-- url     : https://prove2.me/theorems/cd6ab60a-1151-5b28-9277-121d905c3a7e
-- title:
--   Ideal Transport: transport
-- statement:
--   The Ideal Transport construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SpanImageLeOf.lean#L150-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SpanImageLeOf.lean#L150-L160

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
noncomputable section
open GlobalTheory GlobalTheory.IdealTransport

theorem GlobalTheory.IdealTransport.transport : ∀ (D : D7) (X : Fields) (s : Seam D X), (∀ (I : Submodule (𝓞 X.E) X.E) (x : D.host.E), x ∈ idTo s I ↔ s.iE.symm x ∈ I) ∧ (∀ I J : Submodule (𝓞 X.E) X.E, idTo s (I * J) = idTo s I * idTo s J) ∧ idTo s 1 = 1 ∧ (∀ y : X.E, idTo s (Submodule.span (𝓞 X.E) {y}) = Submodule.span (𝓞 D.host.E) {s.iE y}) ∧ (∀ 𝔞 : TaylorLogMetric.IdE D, ∃ I, idTo s I = 𝔞) ∧ ∀ (n : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E n)), TaylorLogMetric.detId D (StandardLatticesGL3.stdL D n) (s.lat N) = idTo s (detLat N) := by sorry
