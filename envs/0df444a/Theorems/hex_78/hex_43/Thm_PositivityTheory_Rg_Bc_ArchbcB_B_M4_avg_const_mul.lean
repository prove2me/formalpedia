-- Prove2me | Theorems.hex_78.hex_43.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_avg_const_mul
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.avg_const_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:43.626871+00:00
-- url     : https://prove2.me/theorems/7843ec32-cdc9-5349-91f8-f5c970bb4346
-- title:
--   M4: avg const mul
-- statement:
--   The M4 construction uses the avg const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/TwistedOrbitalIntegralIndicatorInvIndex.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/HilbertNinetyNorms/TwistedOrbitalIntegralIndicatorInvIndex.lean#L22-L31

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
import Definitions.hex_c7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_TwistedOrbitalIntegralIndicatorInvIndex
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_ed.hex_87.Thm_GlobalTheory_BCT_StTwLevel_avg_const_mul
import Theorems.hex_6a.hex_06.Thm_GlobalTheory_LeviDesc_avg_const_mul
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G] [TopologicalSpace G]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.avg_const_mul {H : Type} [Group H] (c : ℂ) (u : H → ℂ) : avg (fun k => c * u k) = c * avg u := by sorry
