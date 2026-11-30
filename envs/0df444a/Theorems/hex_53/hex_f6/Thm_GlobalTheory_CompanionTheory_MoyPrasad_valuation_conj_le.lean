-- Prove2me | Theorems.hex_53.hex_f6.Thm_GlobalTheory_CompanionTheory_MoyPrasad_valuation_conj_le
-- name    : GlobalTheory.CompanionTheory.MoyPrasad.valuation_conj_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:05:12.769254+00:00
-- url     : https://prove2.me/theorems/53f6420c-8cbe-547a-9873-77b1cfdc6181
-- title:
--   Moy Prasad: valuation conj le
-- statement:
--   The Moy Prasad construction uses the valuation conj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCentralContract.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCentralContract.lean#L80-L87

import Mathlib
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_2c.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCentralContract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoyPrasad
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.IwahoriInj GlobalTheory.DepthZeroJac ValuativeRel Matrix Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {s : ℕ} {d : Fin s → ℕ}

theorem GlobalTheory.CompanionTheory.MoyPrasad.valuation_conj_le {c x : k} (hc : c ≠ 0) (hv : valuation k c ≤ 1) (hx : valuation k x ≤ 1)
    {A B N : ℕ} (h : A + N ≤ B) : valuation k ((c ^ A)⁻¹ * x * c ^ B) ≤ valuation k c ^ N := by sorry
