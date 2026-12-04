-- Prove2me | Theorems.hex_62.hex_04.Thm_PositivityTheory_Rg_BcB_F_Eig_HeckeFixedSubspaceSpan_sep
-- name    : PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:00:55.877393+00:00
-- url     : https://prove2.me/theorems/6204ed1d-32cb-50c1-8fe7-6cd9107a14ec
-- title:
--   Hecke Fixed Subspace Span: sep
-- statement:
--   The Hecke Fixed Subspace Span construction uses the sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L90-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L90-L108

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_8a.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_HeckeSumP
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep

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

theorem PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.sep [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (ρ : Representation ℂ H V) (hρ : ∀ v : V, IsOpen {g : H | ρ g v = v}) (w : V) (hw : ∀ h, ρ h w = w)
    (hφ : ∀ φ : Module.Dual ℂ V, (∀ h, φ ∘ₗ ρ h = φ) → φ w = 0) : w = 0 := by sorry
