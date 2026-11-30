-- Prove2me | Theorems.hex_73.hex_f0.Thm_GlobalTheory_CuspRep_Model_isRegAlg_absC
-- name    : GlobalTheory.CuspRep.Model.isRegAlg_absC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:05:28.606525+00:00
-- url     : https://prove2.me/theorems/73f0f5e5-91ea-4a4c-a8ad-58c48db30e10
-- title:
--   Model: is Reg Alg abs C
-- statement:
--   The Model construction uses the is Reg Alg abs C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SubsingletonRankZero.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SubsingletonRankZero.lean#L53-L56

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr.CharModel
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.Model.isRegAlg_absC (s : ℂ) : (CG.ofChar (absC E s)).IsRegAlg ↔ ∃ n : ℤ, s = n := by sorry
