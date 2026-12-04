-- Prove2me | Theorems.hex_9a.hex_4c.Thm_GlobalTheory_FockHol_invT_mem_KC
-- name    : GlobalTheory.FockHol.invT_mem_KC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:41:33.015806+00:00
-- url     : https://prove2.me/theorems/9a4c8eef-8904-55e6-ae17-c40e09f25f5b
-- title:
--   Fock Hol: inv T mem KC
-- statement:
--   The Fock Hol construction uses the inv T mem KC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L134-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L134-L142

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockHol
open Matrix
open GlobalTheory.Dec GlobalTheory.JointHarm Formalism.REAL
variable {m : ℕ} {ε : Fin m → Bool}

theorem GlobalTheory.FockHol.invT_mem_KC {k : Matrix (Fin m) (Fin m) ℂ} (hk : k ∈ KC ε) : (k⁻¹)ᵀ ∈ KC ε := by sorry
