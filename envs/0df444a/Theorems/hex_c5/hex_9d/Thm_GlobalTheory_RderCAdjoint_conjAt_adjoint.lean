-- Prove2me | Theorems.hex_c5.hex_9d.Thm_GlobalTheory_RderCAdjoint_conjAt_adjoint
-- name    : GlobalTheory.RderCAdjoint.conjAt_adjoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:28:09.114891+00:00
-- url     : https://prove2.me/theorems/c59d0e74-eee7-5cd9-baed-5884aa8c4b6a
-- title:
--   Rder CAdjoint: conj At adjoint
-- statement:
--   The Rder CAdjoint construction uses the conj At adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplexDerivativeAdjointOfSkewForm.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplexDerivativeAdjointOfSkewForm.lean#L21-L27

import Mathlib
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_aa.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexDerivativeAdjointOfSkewForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.RderCAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)

theorem GlobalTheory.RderCAdjoint.conjAt_adjoint (τ : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    conjAt V τ ((gramAt D V τ)⁻¹ * Zᴴ * gramAt D V τ) = -Z := by sorry
