-- Prove2me | Theorems.hex_77.hex_0c.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_annEval__Ann_ne_zero_78f210b90a0e
-- name    : P2M_GroundTheory_PAdicHodge_WAFrac_annEval__Ann_ne_zero_78f210b90a0e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:09:25.102419+00:00
-- url     : https://prove2.me/theorems/770c0569-a067-5048-8751-b57166de3972
-- title:
--   P2 M Ground Theory PAdic Hodge WAFrac ann Eval  Ann ne zero 78f210b90a0e: P2 M Ground Theory PAdic Hodge WAFrac ann Eval  Ann ne zero 78f210b90a0e
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAFrac ann Eval  Ann ne zero 78f210b90a0e construction uses the P2 M Ground Theory PAdic Hodge WAFrac ann Eval  Ann ne zero 78f210b90a0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracHelp.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracHelp.lean#L72-L79

import Mathlib
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem P2M_GroundTheory_PAdicHodge_WAFrac_annEval__Ann_ne_zero_78f210b90a0e {P Q : (𝓣).Pt} (hQ : (𝓣).ptRad Q.1 ∈ Set.Icc (σ0 : ℝ) ρ0)
    (hr : (𝓣).ptRad P.1 = (𝓣).ptRad Q.1) (hPQ : ¬ ∃ u : (𝓣).int, IsUnit u ∧ P.1 = u * Q.1) :
    (𝓣).annEval Q.2 hQ ((𝓣).ξAnn (ρ0 := ρ0) (σ0 := σ0) P.1) ≠ 0 := by sorry

alias «GroundTheory».«PAdicHodge».«WAFrac».«annEval_ξAnn_ne_zero» := P2M_GroundTheory_PAdicHodge_WAFrac_annEval__Ann_ne_zero_78f210b90a0e
