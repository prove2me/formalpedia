-- Prove2me | Theorems.hex_83.hex_14.Thm_Formalism_MainNotions_flipTwoThree_jet_bd
-- name    : Formalism.MainNotions.flipTwoThree.jet_bd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:51.213448+00:00
-- url     : https://prove2.me/theorems/8314b84d-18fb-5e9f-86be-4133d0c3b46b
-- title:
--   flip Two Three: jet bd
-- statement:
--   The flip Two Three construction uses the jet bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1963-L1971
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1963-L1971

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.jet_bd (D : D7) (hJ : JetInt D) (i : ℕ) (s : D.what₂.LL →+* ℂ) (Th : (Gx D i → ℂ) → ℂ)
    (cf : (Gx D i →₀ ℕ) → ℂ) (S2 : ℝ)
    (h1 : ∀ z, HasSum (fun e => cf e * e.prod fun g k => z g ^ k) (Th z)) (h2 : ∀ z, dens D i s Th z ≤ S2)
    (n : D.what₂.Tau → ℕ) (E : Finset (Gx D i →₀ ℕ))
    (hE : ∀ e ∈ E, ∀ τ, ∑ ac : Fin (D.R.N i) × Fin (D.R.N (i + 1)), e (τ, ac) = n τ) :
    jetN D i s cf n E ≤ S2 * jetF D i n := by sorry
