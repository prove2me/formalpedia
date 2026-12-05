-- Prove2me | Theorems.hex_a3.hex_f2.Thm_GlobalTheory_SplitIndexLocal_mem_map_iff
-- name    : GlobalTheory.SplitIndexLocal.mem_map_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:14:57.298084+00:00
-- url     : https://prove2.me/theorems/a3f28ffd-478e-5d5a-96d7-6431f74c7e20
-- title:
--   Split Index Local: mem map iff
-- statement:
--   The Split Index Local construction uses the mem map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeIndexSplitPlaceEqProductLocal.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeIndexSplitPlaceEqProductLocal.lean#L48-L59

import Mathlib
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeIndexSplitPlaceEqProductLocal
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke GlobalTheory.RawLift
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitIndexLocal
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem GlobalTheory.SplitIndexLocal.mem_map_iff {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (hAB : A * B = 1) (x : Fin r → K) :
    x ∈ (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (A.mulVecLin.restrictScalars O) ↔
      B *ᵥ x ∈ Submodule.span O (Set.range (Pi.basisFun K (Fin r))) := by sorry
