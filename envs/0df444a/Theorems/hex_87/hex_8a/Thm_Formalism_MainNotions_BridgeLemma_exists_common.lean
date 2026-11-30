-- Prove2me | Theorems.hex_87.hex_8a.Thm_Formalism_MainNotions_BridgeLemma_exists_common
-- name    : Formalism.MainNotions.BridgeLemma.exists_common
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:54:35.605152+00:00
-- url     : https://prove2.me/theorems/878a96a8-5352-5c8c-b653-e3021c4ccf64
-- title:
--   Bridge Lemma: exists common
-- statement:
--   The Bridge Lemma construction uses the exists common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L185-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L185-L196

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
omit H

theorem Formalism.MainNotions.BridgeLemma.exists_common (p : HeightOneSpectrum (𝓞 F)) (S : Finset E) (c : E)
    (h : ∀ x ∈ S, atP p (1 : FractionalIdeal (𝓞 E)⁰ E) (x * c)) :
    ∃ a : 𝓞 F, a ∉ p.asIdeal ∧ ∀ x ∈ S, algebraMap F E (a : F) * (x * c) ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := by sorry
