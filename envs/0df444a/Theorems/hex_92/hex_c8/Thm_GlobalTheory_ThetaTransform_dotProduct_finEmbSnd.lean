-- Prove2me | Theorems.hex_92.hex_c8.Thm_GlobalTheory_ThetaTransform_dotProduct_finEmbSnd
-- name    : GlobalTheory.ThetaTransform.dotProduct_finEmbSnd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:22:41.509265+00:00
-- url     : https://prove2.me/theorems/92c86d99-4aa5-5882-a577-41640418a98b
-- title:
--   Theta Transform: dot Product fin Emb Snd
-- statement:
--   The Theta Transform construction uses the dot Product fin Emb Snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseThetaTransformHasLevelCompactFiniteSuppor.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseThetaTransformHasLevelCompactFiniteSuppor.lean#L22-L33

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasisStatement
import Definitions.hex_78.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseThetaTransformHasLevelCompactFiniteSuppor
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
open GlobalTheory GlobalTheory.ThetaTransform

theorem GlobalTheory.ThetaTransform.dotProduct_finEmbSnd {F : Type} [Field F] [NumberField F] {N : ℕ} (x : Fin N → AF F) (v : Fin N → Af F) :
    x ⬝ᵥ (finEmbSnd F N v).2 = pairA F 0 (Bd (Af F) (half F N) (fin x) v) := by sorry
