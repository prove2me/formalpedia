-- Prove2me | Theorems.hex_b9.hex_34.Thm_PositivityTheory_Rg_Rs_InductionInStages_val_stdBlocks_const
-- name    : PositivityTheory.Rg.Rs.InductionInStages.val_stdBlocks_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:01.919913+00:00
-- url     : https://prove2.me/theorems/b934d6cd-e645-546e-8f3e-984777105127
-- title:
--   Induction In Stages: val std Blocks const
-- statement:
--   The Induction In Stages construction uses the val std Blocks const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L14-L17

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

theorem PositivityTheory.Rg.Rs.InductionInStages.val_stdBlocks_const {d N : ℕ} (h : ∑ _ : Fin d, a = N) (b : Fin d) (i : Fin a) :
    ((stdBlocks (fun _ : Fin d => a) h ⟨b, i⟩ : Fin N) : ℕ) = (b : ℕ) * a + i := by sorry
