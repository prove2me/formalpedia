-- Prove2me | Theorems.hex_b3.hex_ac.Thm_GlobalTheory_LowRow_StdMass_mem_lattice_of_rational_mem_completion
-- name    : GlobalTheory.LowRow.StdMass.mem_lattice_of_rational_mem_completion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:48:03.546076+00:00
-- url     : https://prove2.me/theorems/b3acc386-b1d5-528a-b9be-b90c790ae404
-- title:
--   Std Mass: mem lattice of rational mem completion
-- statement:
--   The Std Mass construction uses the mem lattice of rational mem completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMassLowerBoundOfOrthonormalLatticeFrames.lean#L48-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMassLowerBoundOfOrthonormalLatticeFrames.lean#L48-L79

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_0d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitaryMatricesFiniteCardLeStatement
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_14.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMassLowerBoundOfOrthonormalLatticeFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
noncomputable section
open GlobalTheory GlobalTheory.LowRow GlobalTheory.LowRow.StdMass
variable {D : D7}

theorem GlobalTheory.LowRow.StdMass.mem_lattice_of_rational_mem_completion (V : HSp D) (v : Fin V.rank → D.host.E)
    (h : (fun k => (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) ⊗ₜ[D.host.F] v k) ∈ latHat D.host.F D.host.E (L0c D V)) : v ∈ L0c D V := by sorry
