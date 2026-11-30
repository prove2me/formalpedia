-- Prove2me | Theorems.hex_5d.hex_f5.Thm_GlobalTheory_SgInf_FolnerLower_hs_adjoint
-- name    : GlobalTheory.SgInf.FolnerLower.hs_adjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:06:05.106785+00:00
-- url     : https://prove2.me/theorems/5df50481-c023-588f-8e31-a62c00e9fc26
-- title:
--   Folner Lower: hs adjoint
-- statement:
--   The Folner Lower construction uses the hs adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsNormSqIintLeLiminf.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsNormSqIintLeLiminf.lean#L30-L42

import Mathlib
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOrbitalIntegralEqInvDegSmulStatement
import Definitions.hex_24.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IintEquivariantStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_d5.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsNormSqIintLeLiminf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FolnerLower
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem GlobalTheory.SgInf.FolnerLower.hs_adjoint [CompleteSpace H] [CompleteSpace G] (A : H →L[ℂ] G) :
    hsNormSq (ContinuousLinearMap.adjoint A) = hsNormSq A := by sorry
