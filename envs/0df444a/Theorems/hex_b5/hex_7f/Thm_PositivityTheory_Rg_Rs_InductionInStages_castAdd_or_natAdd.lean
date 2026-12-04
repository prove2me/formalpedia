-- Prove2me | Theorems.hex_b5.hex_7f.Thm_PositivityTheory_Rg_Rs_InductionInStages_castAdd_or_natAdd
-- name    : PositivityTheory.Rg.Rs.InductionInStages.castAdd_or_natAdd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:24.060475+00:00
-- url     : https://prove2.me/theorems/b57f3da1-d914-58e2-adcc-bff9fcb5f5ef
-- title:
--   Induction In Stages: cast Add or nat Add
-- statement:
--   The Induction In Stages construction uses the cast Add or nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L86-L91

import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_7f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipLevIntegral
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_a4.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InductionInStages
variable {R : Type} [CommRing R] {a d₁ d₂ r s : ℕ}

theorem PositivityTheory.Rg.Rs.InductionInStages.castAdd_or_natAdd (b : Fin (d₁ + d₂)) : (∃ c, b = Fin.castAdd d₂ c) ∨ ∃ c, b = Fin.natAdd d₁ c := by sorry
