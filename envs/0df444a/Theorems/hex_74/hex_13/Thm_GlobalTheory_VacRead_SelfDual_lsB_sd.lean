-- Prove2me | Theorems.hex_74.hex_13.Thm_GlobalTheory_VacRead_SelfDual_lsB_sd
-- name    : GlobalTheory.VacRead.SelfDual.lsB_sd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:48:44.298035+00:00
-- url     : https://prove2.me/theorems/7413ba45-e489-5667-91b9-bb379270389a
-- title:
--   Self Dual: ls B sd
-- statement:
--   The Self Dual construction uses the ls B sd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDual.lean#L121-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvDifferentLatticeProductHermitianIsSelfDual.lean#L121-L194

import Mathlib
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
import Definitions.hex_a2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealExtendConjMulEqAbsNormStatement
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_f7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDifferentLatticeProductHermitianIsSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Pointwise
open GlobalTheory GlobalTheory.VacRead GlobalTheory.VacRead.SelfDual
open GlobalTheory.InertSign (IntE hE)

theorem GlobalTheory.VacRead.SelfDual.lsB_sd (D : Formalism.BasicNotions.D7) (cc : Ideal (𝓞 D.host.K)) (r : D.host.E) (a : ℕ) (hcc : cc ≠ ⊥)
    (hs : GlobalTheory.NormExact.IsScale D cc r) : Formalism.MainNotions.StandardLatticesGL3.SD D (lsB D cc r a) := by sorry
