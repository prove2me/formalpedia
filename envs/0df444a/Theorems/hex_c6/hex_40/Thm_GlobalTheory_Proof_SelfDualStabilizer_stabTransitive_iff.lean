-- Prove2me | Theorems.hex_c6.hex_40.Thm_GlobalTheory_Proof_SelfDualStabilizer_stabTransitive_iff
-- name    : GlobalTheory.Proof.SelfDualStabilizer.stabTransitive_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:24:10.442166+00:00
-- url     : https://prove2.me/theorems/c6409ad0-9607-57ec-89da-f00b8d8a64ae
-- title:
--   Self Dual Stabilizer: stab Transitive iff
-- statement:
--   The Self Dual Stabilizer construction uses the stab Transitive iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualStabilizer.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SelfDualStabilizer.lean#L54-L64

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

theorem GlobalTheory.Proof.SelfDualStabilizer.stabTransitive_iff :
    GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeOrthogonalParts.StabTransitive ↔ GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers.StabTransitive := by sorry
