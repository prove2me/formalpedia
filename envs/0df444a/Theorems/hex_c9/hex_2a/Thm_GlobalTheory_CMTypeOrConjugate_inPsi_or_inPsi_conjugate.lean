-- Prove2me | Theorems.hex_c9.hex_2a.Thm_GlobalTheory_CMTypeOrConjugate_inPsi_or_inPsi_conjugate
-- name    : GlobalTheory.CMTypeOrConjugate.inPsi_or_inPsi_conjugate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:36:45.601663+00:00
-- url     : https://prove2.me/theorems/c92a260b-3708-537c-9d64-771733d78c4a
-- title:
--   CMType Or Conjugate: in Psi or in Psi conjugate
-- statement:
--   The CMType Or Conjugate construction uses the in Psi or in Psi conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InPsiOrInPsiConjugate.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InPsiOrInPsiConjugate.lean#L22-L35

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InPsiOrInPsiConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMTypeOrConjugate
open NumberField

theorem GlobalTheory.CMTypeOrConjugate.inPsi_or_inPsi_conjugate {E : Type} [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (τ : E →+* ℂ) :
    Formalism.L2.Pj.InPsi H τ ∨ Formalism.L2.Pj.InPsi H (ComplexEmbedding.conjugate τ) := by sorry
