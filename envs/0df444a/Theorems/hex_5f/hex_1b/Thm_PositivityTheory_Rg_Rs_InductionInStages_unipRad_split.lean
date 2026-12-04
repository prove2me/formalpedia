-- Prove2me | Theorems.hex_5f.hex_1b.Thm_PositivityTheory_Rg_Rs_InductionInStages_unipRad_split
-- name    : PositivityTheory.Rg.Rs.InductionInStages.unipRad_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:29.061634+00:00
-- url     : https://prove2.me/theorems/5f1b2a9d-9677-5e99-a54d-c695964715b6
-- title:
--   Induction In Stages: unip Rad split
-- statement:
--   The Induction In Stages construction uses the unip Rad split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L124-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean#L124-L171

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

theorem PositivityTheory.Rg.Rs.InductionInStages.unipRad_split (h₁ : ∑ _ : Fin d₁, a = r) (h₂ : ∑ _ : Fin d₂, a = s) (H : ∑ _ : Fin (d₁ + d₂), a = r + s)
    {v : GL (Fin (r + s)) R} (hv : v ∈ unipRad R (stdBlocks (fun _ : Fin (d₁ + d₂) => a) H)) :
    ∃ (x : BlockIx (r + s) r → R) (v₁ : GL (Fin r) R) (v₂ : GL (Fin s) R),
      v₁ ∈ unipRad R (stdBlocks (fun _ : Fin d₁ => a) h₁) ∧ v₂ ∈ unipRad R (stdBlocks (fun _ : Fin d₂ => a) h₂) ∧
      v = unip x * lev R r s (v₁, v₂) := by sorry
