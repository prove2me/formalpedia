-- Prove2me | Theorems.hex_78.hex_72.Thm_PositivityTheory_Rg_BcB_F_Eig_HeckeFixedSubspaceSpan_avg_right
-- name    : PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.avg_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:01:17.336658+00:00
-- url     : https://prove2.me/theorems/787255bb-1137-5da8-903d-399f19919f9b
-- title:
--   Hecke Fixed Subspace Span: avg right
-- statement:
--   The Hecke Fixed Subspace Span construction uses the avg right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L51-L59

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_8a.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_HeckeSumP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig
open PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.avg_right (ρ : Representation ℂ H V) (S : Subgroup H) [S.Normal] [Fintype (H ⧸ S)] (x : V)
    (hx : ∀ h ∈ S, ρ h x = x) (j : H) :
    ∑ r : H ⧸ S, ρ r.out (ρ j x) = ∑ r : H ⧸ S, ρ r.out x := by sorry
