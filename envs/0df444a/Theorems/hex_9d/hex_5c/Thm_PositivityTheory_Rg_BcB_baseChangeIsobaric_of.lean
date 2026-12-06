-- Prove2me | Theorems.hex_9d.hex_5c.Thm_PositivityTheory_Rg_BcB_baseChangeIsobaric_of
-- name    : PositivityTheory.Rg.BcB.baseChangeIsobaric_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:32.291495+00:00
-- url     : https://prove2.me/theorems/9d5cfd21-bdbb-5174-8b8e-e4fafe4af32f
-- title:
--   Bc B: base Change Isobaric of
-- statement:
--   The Bc B construction uses the base Change Isobaric of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/BaseChangeIsobaricOf.lean#L81-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/BaseChangeIsobaricOf.lean#L81-L99

import Mathlib
import Definitions.hex_69.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_AtPlace
import Definitions.hex_29.hex_10.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitS
import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_LocalL
import Definitions.hex_fd.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_InertR
import Definitions.hex_7f.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitSph
import Definitions.hex_51.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_UnramB
import Definitions.hex_df.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.PfBCI

theorem PositivityTheory.Rg.BcB.baseChangeIsobaric_of (hS : RunSplit) (hI : RunInert) (hR : Rigid) : GlobalTheory.Published.BaseChangeIsobaric := by sorry
