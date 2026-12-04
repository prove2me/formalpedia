-- Prove2me | Theorems.hex_b4.hex_1f.Thm_GlobalTheory_PstFaithful_exists_restrict
-- name    : GlobalTheory.PstFaithful.exists_restrict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:19:24.038923+00:00
-- url     : https://prove2.me/theorems/b41f680b-4894-5a09-b56b-f1fc21530157
-- title:
--   Pst Faithful: exists restrict
-- statement:
--   The Pst Faithful construction uses the exists restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfWdMkPhiDPow.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfWdMkPhiDPow.lean#L92-L100

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Theorems.hex_43.hex_17.Thm_CrisRestriction_Bridge_CrisIncl_exists_restrict
import Theorems.hex_40.hex_af.Thm_Formalism_FrobeniusOrbits_Galois_exists_restrict
import Theorems.hex_12.hex_a8.Thm_GlobalTheory_CrisIncl_exists_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstFaithful
variable {l : ℕ} [hl : Fact l.Prime] (LL : FinExt l)

theorem GlobalTheory.PstFaithful.exists_restrict (g : GQ l) : ∃ t : ↥(MaximalUnramifiedExtension l) →ₐ[ℚ_[l]] ↥(MaximalUnramifiedExtension l), ∀ c, (t c : Om l) = g c := by sorry
