-- Prove2me | Theorems.hex_96.hex_96.Thm_Formalism_MainNotions_BridgeLemma_approx_gen
-- name    : Formalism.MainNotions.BridgeLemma.approx_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:11:39.407054+00:00
-- url     : https://prove2.me/theorems/9696c582-1a93-503b-9e31-f3dd63481b12
-- title:
--   Bridge Lemma: approx gen
-- statement:
--   The Bridge Lemma construction uses the approx gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L65-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L65-L90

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

theorem Formalism.MainNotions.BridgeLemma.approx_gen (p : HeightOneSpectrum (𝓞 F)) (U : ∀ p, AddSubgroup (A p).Ep) (hU : ∀ p, IsOpen (U p : Set (A p).Ep))
    (hle : ∀ p, (U p : Set (A p).Ep) ⊆ (A p).O)
    (hfin : {p | (U p : Set (A p).Ep) ≠ ((A p).O : Set (A p).Ep)}.Finite) (y : (A p).Ep) (hy : y ∈ (A p).O) :
    ∃ z : 𝓞 E, (A p).ιE (z : E) - y ∈ U p ∧ ∀ p', p' ≠ p → (A p').ιE (z : E) ∈ U p' := by sorry
