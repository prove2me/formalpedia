-- Prove2me | Theorems.hex_52.hex_b8.Thm_PI_VolStabS_DeterminantAdmissible_detAdm_gen
-- name    : PI.VolStabS.DeterminantAdmissible.detAdm_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:29:21.416591+00:00
-- url     : https://prove2.me/theorems/52b8dd32-d80b-51fa-b903-041cf286bdb6
-- title:
--   Determinant Admissible: det Adm gen
-- statement:
--   The Determinant Admissible construction uses the det Adm gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DetAdm.lean#L13-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DetAdm.lean#L13-L100

import Mathlib
import Definitions.hex_f7.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmC
import Definitions.hex_63.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvSt
import Definitions.hex_23.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  PI.VolStabS.PositiveNearLattice MeasurableSpace PI.VolFromSW PI.VolStabS
open scoped TensorProduct ENNReal RestrictedProduct CompactlySupported

theorem PI.VolStabS.DeterminantAdmissible.detAdm_gen {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {a M : ℕ} (ν1 ν2 : Measure (Fin a → Fin M → AF F ⊗[F] E))
    (h1 : ∀ K, IsCompact K → ν1 K < ⊤) (h2 : ∀ K, IsCompact K → ν2 K < ⊤)
    (h : ∀ Φ, IsAdm F E Φ → ∫ X, Φ X ∂ν1 = ∫ X, Φ X ∂ν2) : ν1 = ν2 := by sorry
