-- Prove2me | Theorems.hex_56.hex_51.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isIrreducible_multiProd_of_prod__41552b8ec08d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isIrreducible_multiProd_of_prod__41552b8ec08d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:51:29.880004+00:00
-- url     : https://prove2.me/theorems/56512087-2212-5fb3-9bc3-30714615a7c2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD is Irreducible multi Prod of prod  41552b8ec08d: P2 M Global Theory Companion Theory Hypotheses  TD is Irreducible multi Prod of prod  41552b8ec08d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD is Irreducible multi Prod of prod  41552b8ec08d construction uses the P2 M Global Theory Companion Theory Hypotheses  TD is Irreducible multi Prod of prod  41552b8ec08d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L214-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L214-L227

import Mathlib
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartitionStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isIrreducible_multiProd_of_prod__41552b8ec08d {n : Type} [Fintype n] [DecidableEq n] (d : Fin 2 → ℕ)
    (σ : ∀ i, Irr k (d i)) (h2 : (prod₂ (σ 0).π (σ 1).π).IsIrreducible) (e : (Σ i, Fin (d i)) ≃ n) :
    (multiProd e fun i => (σ i).π).IsIrreducible := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«isIrreducible_multiProd_of_prod₂» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isIrreducible_multiProd_of_prod__41552b8ec08d
