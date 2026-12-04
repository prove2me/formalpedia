-- Prove2me | Theorems.hex_84.hex_41.Thm_GlobalTheory_CuspRep_Central_finId_mem_of_pow
-- name    : GlobalTheory.CuspRep.Central.finId_mem_of_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:07:47.851677+00:00
-- url     : https://prove2.me/theorems/8441e541-a84a-5dfc-867e-a9acc50231b9
-- title:
--   Central: fin Id mem of pow
-- statement:
--   The Central construction uses the fin Id mem of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L184-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean#L184-L201

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.Central.finId_mem_of_pow (π : CuspSub E a) (k : (Af E)ˣ) {n : ℕ} (hn : 0 < n)
    (h : finId E k ^ n ∈ scal π) : finId E k ∈ scal π := by sorry
