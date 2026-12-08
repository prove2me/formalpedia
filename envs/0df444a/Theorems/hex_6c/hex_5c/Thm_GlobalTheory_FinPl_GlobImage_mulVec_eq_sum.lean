-- Prove2me | Theorems.hex_6c.hex_5c.Thm_GlobalTheory_FinPl_GlobImage_mulVec_eq_sum
-- name    : GlobalTheory.FinPl.GlobImage.mulVec_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:21:18.803501+00:00
-- url     : https://prove2.me/theorems/6c5ce218-8977-5c83-888d-6c27f59b9153
-- title:
--   Glob Image: mul Vec eq sum
-- statement:
--   The Glob Image construction uses the mul Vec eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualImageAdelicPointWittCore.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualImageAdelicPointWittCore.lean#L106-L110

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_03.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeImageAdelicUnitary
import Definitions.hex_e5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeCompletionAtPlacesMemCompletedHermitianLaStatement
import Definitions.hex_d7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLatticeCompletionAtPlacesOfFinPartMemHatLattiStatement
import Definitions.hex_c7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteComponentUnitaryActingOnFiniteSupporStatement
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualImageAdelicPointWittCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.GlobImage
variable {D : D7}
variable {R : Type} [CommRing R] {m n l : ℕ}

theorem GlobalTheory.FinPl.GlobImage.mulVec_eq_sum (x : Matrix (Fin m) (Fin n) R) (w : Fin n → R) :
    x *ᵥ w = ∑ i, fun k => w i * x k i := by sorry
