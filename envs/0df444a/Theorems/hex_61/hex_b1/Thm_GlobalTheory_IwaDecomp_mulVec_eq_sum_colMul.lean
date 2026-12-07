-- Prove2me | Theorems.hex_61.hex_b1.Thm_GlobalTheory_IwaDecomp_mulVec_eq_sum_colMul
-- name    : GlobalTheory.IwaDecomp.mulVec_eq_sum_colMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:14:09.925938+00:00
-- url     : https://prove2.me/theorems/61b175b9-2511-570a-a307-639d4e0a5191
-- title:
--   Iwa Decomp: mul Vec eq sum col Mul
-- statement:
--   The Iwa Decomp construction uses the mul Vec eq sum col Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L92-L96

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaDecomp
variable {D : D7}

theorem GlobalTheory.IwaDecomp.mulVec_eq_sum_colMul {m n : ℕ} (M : Mx D m n) (a : Fin n → AE D) :
    M *ᵥ a = ∑ i, colMul M i (a i) := by sorry
