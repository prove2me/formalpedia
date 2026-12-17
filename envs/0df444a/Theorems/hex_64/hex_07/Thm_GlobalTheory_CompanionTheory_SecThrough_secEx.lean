-- Prove2me | Theorems.hex_64.hex_07.Thm_GlobalTheory_CompanionTheory_SecThrough_secEx
-- name    : GlobalTheory.CompanionTheory.SecThrough.secEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:23:31.979308+00:00
-- url     : https://prove2.me/theorems/64070fc0-345e-5969-a0cc-bd5115c758d4
-- title:
--   Sec Through: sec Ex
-- statement:
--   The Sec Through construction uses the sec Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionExistsAlt.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionExistsAlt.lean#L11-L31

import Mathlib
import Definitions.hex_6d.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_IsPairLevel
import Definitions.hex_cd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionExistsAlt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.Ex0 PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecThrough

theorem GlobalTheory.CompanionTheory.SecThrough.secEx : SecEx := by sorry
