-- Prove2me | Theorems.hex_90.hex_6b.Thm_GlobalTheory_BlockWindow_JJ_finite_ncard
-- name    : GlobalTheory.BlockWindow.JJ_finite_ncard
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:33:27.998138+00:00
-- url     : https://prove2.me/theorems/906b8f2a-c4c0-5b00-acb6-be6f36f44edb
-- title:
--   Block Window: JJ finite ncard
-- statement:
--   The Block Window construction uses the JJ finite ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgeTateJumpWindowOfJumpSets.lean#L12-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HodgeTateJumpWindowOfJumpSets.lean#L12-L34

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_c3.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JumpWindow
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgeTateJumpWindowOfJumpSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.BlockWindow
open Formalism.MainNotions.AdmissibleParameterJ

theorem GlobalTheory.BlockWindow.JJ_finite_ncard {D : D7} (L : SizeData₂ D) (hb : AdmissibleParameterJ.CloudCentreDistance L) (hn : 0 < D.R.nV) (up : Bool) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ D.R.m) (ρ : D.what₂.Tau) : (JJ D up j ρ).Finite ∧ (JJ D up j ρ).ncard = D.R.nV := by sorry
