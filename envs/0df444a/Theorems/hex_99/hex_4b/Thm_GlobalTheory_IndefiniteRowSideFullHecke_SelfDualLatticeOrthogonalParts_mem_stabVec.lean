-- Prove2me | Theorems.hex_99.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeOrthogonalParts_mem_stabVec
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeOrthogonalParts.mem_stabVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:47:07.213801+00:00
-- url     : https://prove2.me/theorems/994b2bb8-b5e5-57f7-ae47-9167d7e31ac3
-- title:
--   Self Dual Lattice Orthogonal Parts: mem stab Vec
-- statement:
--   The Self Dual Lattice Orthogonal Parts construction uses the mem stab Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StabilizerCompletions.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/StabilizerCompletions.lean#L89-L95

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerCompletions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeOrthogonalParts
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
omit [NumberField E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeOrthogonalParts.mem_stabVec (x : Fin M → E) (k : HA (Af F) σ J) :
    k ∈ stabVec σ J x ↔ actVec σ J k (ratVec F x) = ratVec F x := by sorry
