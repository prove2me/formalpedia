-- Prove2me | Theorems.hex_a7.hex_bd.Thm_GlobalTheory_Proof_SelfDualStabilizer_stabHat_eq
-- name    : GlobalTheory.Proof.SelfDualStabilizer.stabHat_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:24:10.030419+00:00
-- url     : https://prove2.me/theorems/a7bd381c-e642-59cd-aa55-63b37b482cc1
-- title:
--   Self Dual Stabilizer: stab Hat eq
-- statement:
--   The Self Dual Stabilizer construction uses the stab Hat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualStabilizer.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualStabilizer.lean#L39-L41

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerCompletions
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_b6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.SelfDualStabilizer
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
omit [NumberField E]

theorem GlobalTheory.Proof.SelfDualStabilizer.stabHat_eq (S : Set (Fin M → E)) :
    GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeOrthogonalParts.stabHat σ J S = GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers.stabLat (Af F) σ J (latHat F E S) := by sorry
