-- Prove2me | Theorems.hex_60.hex_a5.Thm_PI_AmpOrbQuot_exists_isOrbQuot_of_isHaarOn
-- name    : PI.AmpOrbQuot.exists_isOrbQuot_of_isHaarOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:48:38.600839+00:00
-- url     : https://prove2.me/theorems/60a51a0b-a049-5fe8-ae06-f797f644ce8b
-- title:
--   Amp Orb Quot: exists is Orb Quot of is Haar On
-- statement:
--   The Amp Orb Quot construction uses the exists is Orb Quot of is Haar On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpOrbQuot.lean#L18-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpOrbQuot.lean#L18-L66

import Definitions.hex_05.hex_80.Def_Formalism_PeriodIntegrals_AmpOrbQ
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Definitions.hex_d0.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpOrbQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon

theorem PI.AmpOrbQuot.exists_isOrbQuot_of_isHaarOn {k r : ℕ} (L : LocBessel k r) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (μR : Measure (Mt k r)) (hg : g ∈ UH (Hpk k r)) (hμ : IsHaarOn (RStab k r g) μR)
    [SFinite L.μN] (hN : ∀ s ∈ Nset k r, L.μN.map (lmulM s) = L.μN) (hc : L.μN (NS k r)ᶜ = 0) :
    ∃ ν : Measure (PairSp k r), IsOrbQuot L g μR ν := by sorry
