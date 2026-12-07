-- Prove2me | Theorems.hex_9f.hex_08.Thm_GlobalTheory_IwaDecomp_hermAt_colMul
-- name    : GlobalTheory.IwaDecomp.hermAt_colMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:14:34.044408+00:00
-- url     : https://prove2.me/theorems/9f083af2-8a85-5ff8-8fb5-6c6330d43ab2
-- title:
--   Iwa Decomp: herm At col Mul
-- statement:
--   The Iwa Decomp construction uses the herm At col Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L85-L90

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

theorem GlobalTheory.IwaDecomp.hermAt_colMul (S : HSp D) {ρ : ℕ} (M : Mx D S.rank ρ) (i : Fin ρ) (a : AE D) (z : Fin S.rank → AE D) :
    hermAt S z (colMul M i a) = cA D a * ((adj M ⬝ gA S) *ᵥ z) i := by sorry
