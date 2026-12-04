-- Prove2me | Theorems.hex_bb.hex_2e.Thm_PositivityTheory_ThK_LinAct_dbl_fix
-- name    : PositivityTheory.ThK.LinAct.dbl_fix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:06:08.657078+00:00
-- url     : https://prove2.me/theorems/bb2e7091-f9bc-50ce-b85b-7241e25fdf2a
-- title:
--   Lin Act: dbl fix
-- statement:
--   The Lin Act construction uses the dbl fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/LinearAct.lean#L20-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/LinearAct.lean#L20-L88

import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_0b.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LinearActInt
import Definitions.hex_e6.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LinearActAlg
import Definitions.hex_c2.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DblCoordUnique
import Definitions.hex_49.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SplitQuadraticAlgebraOrderStatement
import Definitions.hex_5d.hex_63.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LinearAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.WeilM MeasureTheory PositivityTheory.ThKH.Evl
open PositivityTheory PositivityTheory.ThK
open PositivityTheory.ThK.LinAct
variable {k : Type} [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Invertible (2 : k)]
  {K : Type} [CommRing K] [Nontrivial K] [Algebra k K] {c : K →ₐ[k] K} {ψ : AddChar k ℂ} {ξ₀ ξ : K}
  {α β ν κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ]
  {JA : Matrix α α K} {JB : Matrix β β K} {Cy : Matrix β ν K}

theorem PositivityTheory.ThK.LinAct.dbl_fix (hc : Continuous ψ) (h1 : ψ ≠ 1) (hq : IsQuad c ξ₀) (hA : IsHerm c JA) (hL : IsLagr c JB Cy)
    (dd : Darboux (symp (R := k) c ξ JB (dbl JA)) κ) (om : UG c (dbl JA) →* Module.End ℂ ((κ → k) → ℂ))
    (hs : IsSplitting (sbClass k) ψ dd (actB c) om) (hr : SiegelRule c (sbClass k) ψ ξ JB (dbl JA) dd 1 (diagCols α) om)
    (l : ((κ → k) → ℂ) →ₗ[ℂ] ℂ) (hl : ∀ w ∈ lagY dd Cy, ∀ φ ∈ SB (κ → k), l (schr ψ w φ) = l φ)
    (hne : ∃ φ ∈ SB (κ → k), l φ ≠ 0) : ∀ g, ∀ φ ∈ SB (κ → k), l (om g φ) = l φ := by sorry
