-- Prove2me | Theorems.hex_4e.hex_b8.Thm_GlobalTheory_IrrTransfer_span_top_of_irred_algClosed
-- name    : GlobalTheory.IrrTransfer.span_top_of_irred_algClosed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:52.182564+00:00
-- url     : https://prove2.me/theorems/4eb82293-32a2-5e99-8390-c7fe79f00dd7
-- title:
--   Irr Transfer: span top of irred alg Closed
-- statement:
--   The Irr Transfer construction uses the span top of irred alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrrTransferAbsIrr.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrrTransferAbsIrr.lean#L12-L24

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_9e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqBotOrTopOfSpanEqTop
import Definitions.hex_a8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrrTransferAbsIrr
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

theorem GlobalTheory.IrrTransfer.span_top_of_irred_algClosed {Γ : Type} [Group Γ] {k K : Type} [Field k] [Field K] [IsAlgClosed K]
    {r : ℕ} (hr : 1 ≤ r) (rb : Γ →* GL (Fin r) k) (ι : k →+* K)
    (h : ∀ W : Submodule K (Fin r → K), IsInv (mapRep ι rb) W → W = ⊥ ∨ W = ⊤) :
    Submodule.span k (Set.range fun g => (rb g : Matrix (Fin r) (Fin r) k)) = ⊤ := by sorry
