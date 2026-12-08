-- Prove2me | Theorems.hex_b1.hex_74.Thm_GlobalTheory_IwaDecomp_exists_nat_wittCoreInclusion_integral_at_place
-- name    : GlobalTheory.IwaDecomp.exists_nat_wittCoreInclusion_integral_at_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:14:26.486549+00:00
-- url     : https://prove2.me/theorems/b1743d8b-ac9d-58bf-97ec-209f5a817693
-- title:
--   Iwa Decomp: exists nat witt Core Inclusion integral at place
-- statement:
--   The Iwa Decomp construction uses the exists nat witt Core Inclusion integral at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L134-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L134-L145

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

theorem GlobalTheory.IwaDecomp.exists_nat_wittCoreInclusion_integral_at_place {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (v : Pl D) :
    ∃ n : ℕ, 0 < n ∧ ∀ s : Fin S₀.rank → AE D, (∀ i, s i ∈ intAt D (· = v)) →
      ∀ k, (d.j0 *ᵥ ((n : AE D) • s)) k ∈ intAt D (· = v) := by sorry
