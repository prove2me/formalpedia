-- Prove2me | Theorems.hex_64.hex_bc.Thm_GlobalTheory_Mem_R3_RowLat_mem_selfDualLatticeCoords_iff_integral_posSpace
-- name    : GlobalTheory.Mem.R3.RowLat.mem_selfDualLatticeCoords_iff_integral_posSpace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:06:30.645821+00:00
-- url     : https://prove2.me/theorems/64bc187d-2e37-5dcf-a8d3-561cd1867520
-- title:
--   Row Lat: mem self Dual Lattice Coords iff integral pos Space
-- statement:
--   The Row Lat construction uses the mem self Dual Lattice Coords iff integral pos Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSelfDualLatticeCoordsIffIntegralPosSpace.lean#L191-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSelfDualLatticeCoordsIffIntegralPosSpace.lean#L191-L220

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_2a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSelfDualLatticeCoordsIffIntegralPosSpace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowLat

theorem GlobalTheory.Mem.R3.RowLat.mem_selfDualLatticeCoords_iff_integral_posSpace (D : D7) (W : HSpace D.host.E) (hstar : ∀ x : D.host.E, IsIntegral ℤ x → IsIntegral ℤ (star x)) (N : ℕ)
    (hW : W = Formalism.BasicNotions.Examples₂.posSpace hstar N) (x : Fin W.rank → D.host.E) :
    x ∈ L0c D W ↔ ∀ i, x i ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E) := by sorry
