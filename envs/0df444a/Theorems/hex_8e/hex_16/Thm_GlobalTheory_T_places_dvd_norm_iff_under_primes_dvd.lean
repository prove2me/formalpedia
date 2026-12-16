-- Prove2me | Theorems.hex_8e.hex_16.Thm_GlobalTheory_T_places_dvd_norm_iff_under_primes_dvd
-- name    : GlobalTheory.T.places_dvd_norm_iff_under_primes_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:13:22.805215+00:00
-- url     : https://prove2.me/theorems/8e16fcda-b54b-5ae2-b5b2-c81b8613d13c
-- title:
--   T: places dvd norm iff under primes dvd
-- statement:
--   The T construction uses the places dvd norm iff under primes dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlacesDvdNormIffUnderPrimesDvdStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlacesDvdNormIffUnderPrimesDvdStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ce.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacesDvdNormIffUnderPrimesDvd
import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_c7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacesDvdNormIffUnderPrimesDvdStatement
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.places_dvd_norm_iff_under_primes_dvd : ∀ (D : Formalism.BasicNotions.D7) (π π' : 𝓞 D.host.E) (T : ℕ), (π' : D.host.E) = star (π : D.host.E) → π * π' = (T : 𝓞 D.host.E) → π ≠ 0 → ∀ x : HeightOneSpectrum (𝓞 D.host.F), (T : 𝓞 D.host.F) ∈ x.asIdeal ↔ ∃ w ∈ Formalism.L2.Col.divs π, w.under (𝓞 D.host.F) = x := by sorry
