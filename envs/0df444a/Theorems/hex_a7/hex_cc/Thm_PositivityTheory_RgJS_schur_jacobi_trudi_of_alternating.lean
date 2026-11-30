-- Prove2me | Theorems.hex_a7.hex_cc.Thm_PositivityTheory_RgJS_schur_jacobi_trudi_of_alternating
-- name    : PositivityTheory.RgJS.schur_jacobi_trudi_of_alternating
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:52.147195+00:00
-- url     : https://prove2.me/theorems/a7cc11ed-1f36-56ce-93e6-f483588d9786
-- title:
--   Rg JS: schur jacobi trudi of alternating
-- statement:
--   The Rg JS construction uses the schur jacobi trudi of alternating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L69-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/AlternantEvaluation/SchurJacobiTrudiOfAlternating.lean#L69-L82

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_b8.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_AlternantEvaluation_SchurJacobiTrudiOfAlternating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical AddMonoidAlgebra
open PositivityTheory PositivityTheory.RgJS
open SchurJacobiTrudiEvaluation

theorem PositivityTheory.RgJS.schur_jacobi_trudi_of_alternating : AltJT → SchurJT := by sorry
