-- Prove2me | Theorems.hex_c8.hex_f5.Thm_GlobalTheory_DatTransport_homAtP_iff
-- name    : GlobalTheory.DatTransport.homAtP_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T16:41:34.400546+00:00
-- url     : https://prove2.me/theorems/c8f5a063-ef25-5d6f-8fd0-6f0f25ab1fa6
-- title:
--   Dat Transport: hom At P iff
-- statement:
--   The Dat Transport construction uses the hom At P iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L176-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L176-L197

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}

theorem GlobalTheory.DatTransport.homAtP_iff (Q : HeightOneSpectrum (𝓞 X.E)) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
    (f : (Fin a → D.host.E) ≃ₗ[D.host.E] (Fin a → D.host.E)) (f' : (Fin b → D.host.E) ≃ₗ[D.host.E] (Fin b → D.host.E))
    (w : HomE D.host.E a b) :
    (∀ y ∈ Formalism.HermitianLatticesTheory.localization₂ (seamP s Q).asIdeal ((s.lat N).map (f.toLinearMap.restrictScalars (𝓞 D.host.E))),
        w y ∈ Formalism.HermitianLatticesTheory.localization₂ (seamP s Q).asIdeal ((s.lat N').map (f'.toLinearMap.restrictScalars (𝓞 D.host.E)))) ↔
      ∀ u ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal N, seamHom s (inFr f f' w) u ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal N' := by sorry
