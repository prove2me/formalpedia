-- Prove2me | Theorems.hex_cd.hex_96.Thm_GlobalTheory_T_fontaine_t_isUnit_bcris_and_uniformizer_bdRPlus
-- name    : GlobalTheory.T.fontaine_t_isUnit_bcris_and_uniformizer_bdRPlus
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:12:04.255391+00:00
-- url     : https://prove2.me/theorems/cd968375-6eaa-5d65-bfb0-0e3436a0ac76
-- title:
--   T: fontaine t is Unit bcris and uniformizer bd RPlus
-- statement:
--   The T construction uses the fontaine t is Unit bcris and uniformizer bd RPlus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FontaineTIsUnitBcrisAndUniformizerBdRPlusStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FontaineTIsUnitBcrisAndUniformizerBdRPlusStatement.lean#L8-L9

import Mathlib
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_c8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fontaine_t_isUnit_bcris_and_uniformizer_bdRPlus : ∀ (l : ℕ) [Fact l.Prime], ∀ C : Core l, IsUnit (algebraMap (Per.Acris l) (Per.Bcris l) C.t) ∧ C.j C.t ∈ Per.FilP l 1 ∧ C.j C.t ∉ Per.FilP l 2 ∧ IsUnit (l : Per.Bcris l) := by sorry
