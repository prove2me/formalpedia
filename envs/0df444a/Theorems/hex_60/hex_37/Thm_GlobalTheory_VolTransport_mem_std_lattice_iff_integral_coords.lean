-- Prove2me | Theorems.hex_60.hex_37.Thm_GlobalTheory_VolTransport_mem_std_lattice_iff_integral_coords
-- name    : GlobalTheory.VolTransport.mem_std_lattice_iff_integral_coords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:49:11.61404+00:00
-- url     : https://prove2.me/theorems/603759d3-8433-532e-97b2-f77a09c26dba
-- title:
--   Vol Transport: mem std lattice iff integral coords
-- statement:
--   The Vol Transport construction uses the mem std lattice iff integral coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsVolumeTransportOfLatticeIsometry.lean#L235-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsVolumeTransportOfLatticeIsometry.lean#L235-L243

import Mathlib
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsVolumeTransportOfLatticeIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VolTransport
open Formalism.UG

theorem GlobalTheory.VolTransport.mem_std_lattice_iff_integral_coords (D : D7) (V V' : HSp D) (e : V.V →ₗ[D.host.E] V'.V)
    (hL : ∀ x, x ∈ V.L0 → e x ∈ V'.L0) (x : Fin V.rank → D.host.E) (hx : x ∈ L0c D V) :
    LinearMap.toMatrix V.frame V'.frame e *ᵥ x ∈ L0c D V' := by sorry
