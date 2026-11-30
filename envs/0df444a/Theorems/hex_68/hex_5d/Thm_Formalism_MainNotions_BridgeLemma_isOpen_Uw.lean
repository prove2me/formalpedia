-- Prove2me | Theorems.hex_68.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_isOpen_Uw
-- name    : Formalism.MainNotions.BridgeLemma.isOpen_Uw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:55:48.031057+00:00
-- url     : https://prove2.me/theorems/685d6bf6-aa40-5e3e-9588-a957c238b4c4
-- title:
--   Bridge Lemma: is Open Uw
-- statement:
--   The Bridge Lemma construction uses the is Open Uw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L42-L44

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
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

theorem Formalism.MainNotions.BridgeLemma.isOpen_Uw (p : HeightOneSpectrum (𝓞 F)) (w : (A p).Ep) : IsOpen (Uw A δ p w : Set (A p).Ep) := by sorry
