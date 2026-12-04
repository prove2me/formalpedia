-- Prove2me | Theorems.hex_cd.hex_43.Thm_GlobalTheory_PDivGroup_subsingleton_omega_of_isEt
-- name    : GlobalTheory.PDivGroup.subsingleton_omega_of_isEt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:21.384813+00:00
-- url     : https://prove2.me/theorems/cd432afe-7461-50e7-9c5d-40f61c4de647
-- title:
--   PDiv Group: subsingleton omega of is Et
-- statement:
--   The PDiv Group construction uses the subsingleton omega of is Et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonInvariantDifferentialsOfEtale.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonInvariantDifferentialsOfEtale.lean#L15-L32

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFiniteStatement
import Definitions.hex_4a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonInvariantDifferentialsOfEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.subsingleton_omega_of_isEt : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (G : PDivGroup p k), G.IsEt → Subsingleton G.omega ∧ Subsingleton G.dual.dual.omega := by sorry
