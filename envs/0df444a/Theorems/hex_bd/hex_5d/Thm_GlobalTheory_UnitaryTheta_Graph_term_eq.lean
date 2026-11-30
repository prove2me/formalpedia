-- Prove2me | Theorems.hex_bd.hex_5d.Thm_GlobalTheory_UnitaryTheta_Graph_term_eq
-- name    : GlobalTheory.UnitaryTheta.Graph.term_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:07.991352+00:00
-- url     : https://prove2.me/theorems/bd5d3f75-29b3-5723-b9d1-b62501f836bf
-- title:
--   Graph: term eq
-- statement:
--   The Graph construction uses the term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PhDetMulIntegral.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PhDetMulIntegral.lean#L22-L30

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_16.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaussianUnitaryStatement
import Definitions.hex_ff.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergReproducingKernelSumSpecStatement
import Definitions.hex_7e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryFiniteGaussSumPhaseRootOfUnityStatement
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralUnfoldFundamentalDomainStatement
import Definitions.hex_f1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhDetMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTheta GlobalTheory.UnitaryTheta.Graph
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.UnitaryTheta.Graph.term_eq (H : Sesq V) (a : V ≃ₗ[ℂ] V) (ha : ∀ z w, H (a z) (a w) = H z w) (α : V → ℂ) (x y z : V)
    (hy : y - a y = x) :
    term H a α x z = α x * cexp (-(π : ℂ) * H x x / 2) *
      cexp (-(π : ℂ) * H (z - a z) z + π * H (y - a y) z + π * H z (-(a.symm x))) := by sorry
