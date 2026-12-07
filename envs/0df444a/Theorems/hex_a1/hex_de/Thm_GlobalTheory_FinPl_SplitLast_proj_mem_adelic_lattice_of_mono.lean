-- Prove2me | Theorems.hex_a1.hex_de.Thm_GlobalTheory_FinPl_SplitLast_proj_mem_adelic_lattice_of_mono
-- name    : GlobalTheory.FinPl.SplitLast.proj_mem_adelic_lattice_of_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:43:07.666006+00:00
-- url     : https://prove2.me/theorems/a1de9ffd-0d3e-5037-9496-c4a0a831021d
-- title:
--   Split Last: proj mem adelic lattice of mono
-- statement:
--   The Split Last construction uses the proj mem adelic lattice of mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/XLastColumnLattice.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/XLastColumnLattice.lean#L15-L34

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatMapVacuumAtGoodPlace
import Definitions.hex_fe.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_XLastColumnLattice
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SplitLast
variable {D : D7}

theorem GlobalTheory.FinPl.SplitLast.proj_mem_adelic_lattice_of_mono {W W₀ : HSp D} {σ : ℕ} (d : HypDec W W₀ σ) {LW : Lat W} {LW₀ : Lat W₀} {v : Pl D}
    (hm : MonoAt d LW LW₀ v) {y : Fin W.rank → AE D} (hy : y ∈ latA W LW (· = v)) :
    d.p0 *ᵥ y ∈ latA W₀ LW₀ (· = v) := by sorry
