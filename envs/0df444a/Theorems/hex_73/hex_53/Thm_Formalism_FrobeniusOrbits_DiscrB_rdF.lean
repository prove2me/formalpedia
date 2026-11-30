-- Prove2me | Theorems.hex_73.hex_53.Thm_Formalism_FrobeniusOrbits_DiscrB_rdF
-- name    : Formalism.FrobeniusOrbits.DiscrB.rdF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T17:40:06.535417+00:00
-- url     : https://prove2.me/theorems/735315b2-6a2f-4506-b421-5bde81e785bb
-- title:
--   Discr B: rd F
-- statement:
--   The Discr B construction uses the rd F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/DiscrB.lean#L224-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/DiscrB.lean#L224-L244

import Mathlib
import Definitions.hex_34.hex_b0.Def_Formalism_FrobeniusOrbits_DiscrMaximalRealCyclotomic
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_06.hex_d5.Def_Formalism_CMTypeGalois_HalfTypesFromGeneral
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField NumberField.InfinitePlace
noncomputable section
open Formalism Formalism.FrobeniusOrbits Formalism.FrobeniusOrbits.DiscrB
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
variable {L : Type} [Field L] [NumberField L]
variable {e q d : ℕ} {ζ a b : L}

theorem Formalism.FrobeniusOrbits.DiscrB.rdF (e q d : ℕ) (hq : 0 < q) (hd : 0 < d) :
    |(((2 : ℤ) ^ (2 ^ (e + 1) * (e + 1) - 2) * ((q * d : ℕ) : ℤ) ^ (2 ^ e) : ℤ) : ℝ)| ^
        ((1 : ℝ) / (2 ^ (e + 1) : ℝ)) =
      (2 : ℝ) ^ ((e : ℝ) + 1 - (2 : ℝ) ^ (-(e : ℝ))) * Real.sqrt ((q : ℝ) * d) := by sorry
