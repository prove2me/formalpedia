-- Prove2me | Theorems.hex_69.hex_4c.Thm_Formalism_MainNotions_LetterSubstitution_expand_sub
-- name    : Formalism.MainNotions.LetterSubstitution.expand_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T04:50:57.379826+00:00
-- url     : https://prove2.me/theorems/694cffb8-ff39-5391-8ad3-85160a9c4a52
-- title:
--   Letter Substitution: expand sub
-- statement:
--   The Letter Substitution construction uses the expand sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/SupportSubNuSet.lean#L50-L56

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_fd.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_MaxTwistDegreePderivLeAddOne
import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]

theorem Formalism.MainNotions.LetterSubstitution.expand_sub (y : MvPolynomial τ Kf) (N : Finset (τ →₀ ℕ)) (hN : y.support ⊆ N) :
    y = ∑ nu' ∈ N, y.coeff nu' • monomial nu' (1 : Kf) := by sorry
