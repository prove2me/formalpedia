-- Prove2me | Theorems.hex_ac.hex_21.Thm_GlobalTheory_EuclidTransport_schwartzTransport_apply
-- name    : GlobalTheory.EuclidTransport.schwartzTransport_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:00:38.047718+00:00
-- url     : https://prove2.me/theorems/ac21705e-00d6-44f8-95c8-ee3ff1881c6d
-- title:
--   Euclid Transport: schwartz Transport apply
-- statement:
--   The Euclid Transport construction uses the schwartz Transport apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzL2EuclideanIdentification.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzL2EuclideanIdentification.lean#L27-L28

import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_a6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsEqTransposeMulDiagonalMul
import Definitions.hex_6a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzL2EuclideanIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Complex GlobalTheory.RealWeil
open scoped Real SchwartzMap ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.EuclidTransport
variable (l : Type) [Fintype l]
variable {l}

theorem GlobalTheory.EuclidTransport.schwartzTransport_apply (φ : 𝓢(l → ℝ, ℂ)) (x : EuclideanSpace ℝ l) :
    schwartzTransport l φ x = φ x.ofLp := by sorry
