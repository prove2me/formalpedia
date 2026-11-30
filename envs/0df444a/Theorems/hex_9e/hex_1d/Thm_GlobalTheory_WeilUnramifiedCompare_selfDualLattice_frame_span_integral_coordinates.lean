-- Prove2me | Theorems.hex_9e.hex_1d.Thm_GlobalTheory_WeilUnramifiedCompare_selfDualLattice_frame_span_integral_coordinates
-- name    : GlobalTheory.WeilUnramifiedCompare.selfDualLattice_frame_span_integral_coordinates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:26:26.06135+00:00
-- url     : https://prove2.me/theorems/9e1d70a3-2b58-5ae1-bfb4-d0d0c077c7fd
-- title:
--   Weil Unramified Compare: self Dual Lattice frame span integral coordinates
-- statement:
--   The Weil Unramified Compare construction uses the self Dual Lattice frame span integral coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemHermitianStandardLatticeIffPairingIntegral.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemHermitianStandardLatticeIffPairingIntegral.lean#L140-L143

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsResolution
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.WeilUnramifiedCompare
open GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown (offS homInt homLat latFin latFinAA mapUp mapDown locPart gramFin AEf vacSign vacSignOf theta0
  HyperspecialFixesVacuum HomLatSelfDual mapUp_add mapUp_neg mapUp_zero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.WeilUnramifiedCompare.selfDualLattice_frame_span_integral_coordinates (V : HSp D) {x y : Fin V.rank → D.host.E} (hx : x ∈ L0c D V) (hy : y ∈ L0c D V) :
    ∃ o : 𝓞 D.host.E, (o : D.host.E) = ∑ i, ∑ k, star (x i) * V.gram i k * y k := by sorry
