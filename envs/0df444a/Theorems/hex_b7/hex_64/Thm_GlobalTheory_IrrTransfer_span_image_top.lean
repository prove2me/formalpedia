-- Prove2me | Theorems.hex_b7.hex_64.Thm_GlobalTheory_IrrTransfer_span_image_top
-- name    : GlobalTheory.IrrTransfer.span_image_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:51.82402+00:00
-- url     : https://prove2.me/theorems/b7648799-ab73-5628-96c2-add485c0bef1
-- title:
--   Irr Transfer: span image top
-- statement:
--   The Irr Transfer construction uses the span image top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrrTransferAbsIrr.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrrTransferAbsIrr.lean#L26-L37

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_9e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqBotOrTopOfSpanEqTop
import Definitions.hex_a8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrrTransferAbsIrr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IrrTransfer
open Matrix

theorem GlobalTheory.IrrTransfer.span_image_top (k' : Type) [Field k'] (n : ℕ) :
    Submodule.span (AlgebraicClosure k')
      ((fun v : Fin n → k' => (algebraMap k' (AlgebraicClosure k')) ∘ v) ''
        ((⊤ : Submodule k' (Fin n → k')) : Set (Fin n → k'))) = ⊤ := by sorry
