-- Prove2me | Theorems.hex_62.hex_38.Thm_GlobalTheory_IwaDecomp_wittCoreProjection_conjTranspose_gram_eq
-- name    : GlobalTheory.IwaDecomp.wittCoreProjection_conjTranspose_gram_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:14:23.492612+00:00
-- url     : https://prove2.me/theorems/62384d58-6fd8-5191-98bd-237128d23da8
-- title:
--   Iwa Decomp: witt Core Projection conj Transpose gram eq
-- statement:
--   The Iwa Decomp construction uses the witt Core Projection conj Transpose gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L98-L100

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

theorem GlobalTheory.IwaDecomp.wittCoreProjection_conjTranspose_gram_eq {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) : adj d.p0 ⬝ gA S₀ = gA S ⬝ d.j0 := by sorry
