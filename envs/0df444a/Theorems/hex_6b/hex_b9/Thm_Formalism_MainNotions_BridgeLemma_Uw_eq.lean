-- Prove2me | Theorems.hex_6b.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_Uw_eq
-- name    : Formalism.MainNotions.BridgeLemma.Uw_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:45.593068+00:00
-- url     : https://prove2.me/theorems/6bb94bf6-fb0c-5668-bab3-98812f5de5b8
-- title:
--   Bridge Lemma: Uw eq
-- statement:
--   The Bridge Lemma construction uses the Uw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L55-L58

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

theorem Formalism.MainNotions.BridgeLemma.Uw_eq (p : HeightOneSpectrum (𝓞 F)) (w : (A p).Ep) (hw : w * algebraMap _ _ (δ p) ∈ (A p).O) :
    (Uw A δ p w : Set (A p).Ep) = ((A p).O : Set (A p).Ep) := by sorry
