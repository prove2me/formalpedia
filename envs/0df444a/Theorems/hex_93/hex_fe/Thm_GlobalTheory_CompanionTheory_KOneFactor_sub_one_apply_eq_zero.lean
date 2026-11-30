-- Prove2me | Theorems.hex_93.hex_fe.Thm_GlobalTheory_CompanionTheory_KOneFactor_sub_one_apply_eq_zero
-- name    : GlobalTheory.CompanionTheory.KOneFactor.sub_one_apply_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:31:56.225403+00:00
-- url     : https://prove2.me/theorems/93fe2631-2285-4c0f-ba47-ebdceefba869
-- title:
--   KOne Factor: sub one apply eq zero
-- statement:
--   The KOne Factor construction uses the sub one apply eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriLeviUnipotentFactor.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriLeviUnipotentFactor.lean#L11-L23

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
import Definitions.hex_5e.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriLeviUnipotentFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KOneFactor
open GlobalTheory.LocGL GlobalTheory.LocGL.IwahoriFactor

theorem GlobalTheory.CompanionTheory.KOneFactor.sub_one_apply_eq_zero {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {n s : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin n)
    {c : GL (Fin n) k} (hc : c ∈ unipRadLower k e) (i j : Fin n)
    (hij : ¬ (e.symm j).1 < (e.symm i).1) : ((c : Matrix (Fin n) (Fin n) k) - 1) i j = 0 := by sorry
