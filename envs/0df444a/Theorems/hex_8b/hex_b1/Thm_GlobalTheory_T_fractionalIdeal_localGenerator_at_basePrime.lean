-- Prove2me | Theorems.hex_8b.hex_b1.Thm_GlobalTheory_T_fractionalIdeal_localGenerator_at_basePrime
-- name    : GlobalTheory.T.fractionalIdeal_localGenerator_at_basePrime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:23:22.062285+00:00
-- url     : https://prove2.me/theorems/8bb16012-e153-5cfe-8528-834749f60127
-- title:
--   T: fractional Ideal local Generator at base Prime
-- statement:
--   The T construction uses the fractional Ideal local Generator at base Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FractionalIdealLocalGeneratorAtBasePrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FractionalIdealLocalGeneratorAtBasePrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_77.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealLocalGeneratorAtBasePrime
import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealLocalGeneratorAtBasePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions IsDedekindDomain NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fractionalIdeal_localGenerator_at_basePrime : ∀ (D : D7) (I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E), I ≠ 0 → ∀ v : HeightOneSpectrum (𝓞 D.host.F), ∃ a : D.host.E, a ≠ 0 ∧ ∃ c : 𝓞 D.host.F, c ∉ v.asIdeal ∧ ((c : D.host.F) : D.host.E) * a ∈ I ∧ ∀ b ∈ I, ∃ o : 𝓞 D.host.E, ((c : D.host.F) : D.host.E) * b = a * (o : D.host.E) := by sorry
