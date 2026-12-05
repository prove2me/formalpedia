-- Prove2me | Theorems.hex_d0.hex_58.Thm_GlobalTheory_RegSch_Inhab_cT_fromCols
-- name    : GlobalTheory.RegSch.Inhab.cT_fromCols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:13:11.476667+00:00
-- url     : https://prove2.me/theorems/d0588a8d-d155-5255-ac05-478ca61037e5
-- title:
--   Inhab: c T from Cols
-- statement:
--   The Inhab construction uses the c T from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L27-L29

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
open Matrix Formalism.UG
variable {A B : Type} [CommRing A] [CommRing B] (σ : A →+* A) {n m k : Type}

theorem GlobalTheory.RegSch.Inhab.cT_fromCols {n₁ n₂ : Type} (x : Matrix m n₁ A) (y : Matrix m n₂ A) :
    cT σ (fromCols x y) = fromRows (cT σ x) (cT σ y) := by sorry
