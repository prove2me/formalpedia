-- Prove2me | Theorems.hex_6c.hex_7c.Thm_GlobalTheory_UnitaryTheta_GaussPhase_finite_quot
-- name    : GlobalTheory.UnitaryTheta.GaussPhase.finite_quot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:26.070748+00:00
-- url     : https://prove2.me/theorems/6c7c2260-66a5-5345-853e-928c85e21935
-- title:
--   Gauss Phase: finite quot
-- statement:
--   The Gauss Phase construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryFiniteGaussSumPhaseRootOfUnity.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryFiniteGaussSumPhaseRootOfUnity.lean#L10-L22

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsZeroOrPosMulRootOfUnityFiniteGaussSum
import Definitions.hex_72.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryFiniteGaussSumPhaseRootOfUnity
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
open GlobalTheory GlobalTheory.UnitaryTheta GlobalTheory.UnitaryTheta.GaussPhase

theorem GlobalTheory.UnitaryTheta.GaussPhase.finite_quot {G : Type} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G] (P : AddSubgroup G)
    [P.FiniteIndex] (φ : P →+ G) (hφ : Function.Injective φ) : Finite (G ⧸ φ.range) := by sorry
