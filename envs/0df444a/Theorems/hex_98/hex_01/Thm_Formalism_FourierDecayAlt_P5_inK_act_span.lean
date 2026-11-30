-- Prove2me | Theorems.hex_98.hex_01.Thm_Formalism_FourierDecayAlt_P5_inK_act_span
-- name    : Formalism.FourierDecayAlt.P5.inK_act_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:59:51.47799+00:00
-- url     : https://prove2.me/theorems/9801f431-a04f-44e2-8873-5dc02d85afa2
-- title:
--   P5: in K act span
-- statement:
--   The P5 construction uses the in K act span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HerClassesOfParts.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HerClassesOfParts.lean#L18-L24

import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_f9.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualFromInputs
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_92.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsInnerAddSmulRight
import Definitions.hex_7a.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerClassesOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P5.inK_act_span {G G' : Set V} (M : SlopeTestRemainingChoices S (Pr V)) (hM : ∀ a b, ∀ Φ ∈ G, (M a b).1 Φ ∈ Submodule.span ℂ G')
    (x : Ix S → V) (hx : ∀ a, x a ∈ Submodule.span ℂ G) : ∀ a, ∑ b, (M a b).1 (x b) ∈ Submodule.span ℂ G' := by sorry
