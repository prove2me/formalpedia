-- Prove2me | Theorems.hex_bb.hex_06.Thm_GlobalTheory_TwU_sigRes_spec
-- name    : GlobalTheory.TwU.sigRes_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:45:30.289411+00:00
-- url     : https://prove2.me/theorems/bb06e40e-c27d-5a26-8f58-263099ba0ab5
-- title:
--   Tw U: sig Res spec
-- statement:
--   The Tw U construction uses the sig Res spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SigWSubPowDvd.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SigWSubPowDvd.lean#L47-L50

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2e.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WittUnramified_GhostComponentG
import Definitions.hex_7f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyCoefficientFieldEmbeddingPadicComplexStatement
import Definitions.hex_2c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRangeWittAlgClosureOfBoundedRingHomStatement
import Definitions.hex_11.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingHomWittAlgClosureEqOfCongrModPrimeStatement
import Definitions.hex_3f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SigWSubPowDvd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TwU.sigRes_spec (G : Formalism.MainNotions.G.GAtP p) (v : Fin G.P.nV) (x : G.P.W v) :
    algebraMap (G.P.W v) (G.P.Qq v) (sigRes G v x) = G.P.σ v (algebraMap (G.P.W v) (G.P.Qq v) x) := by sorry
