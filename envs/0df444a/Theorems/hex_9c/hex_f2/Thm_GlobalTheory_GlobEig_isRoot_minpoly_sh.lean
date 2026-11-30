-- Prove2me | Theorems.hex_9c.hex_f2.Thm_GlobalTheory_GlobEig_isRoot_minpoly_sh
-- name    : GlobalTheory.GlobEig.isRoot_minpoly_sh
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:47.341183+00:00
-- url     : https://prove2.me/theorems/9cf232a6-7ef8-5b86-b2ac-d5df83bd1b6c
-- title:
--   Glob Eig: is Root minpoly sh
-- statement:
--   The Glob Eig construction uses the is Root minpoly sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L166-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L166-L176

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.GlobEig
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.GlobEig.isRoot_minpoly_sh (G : HTGroup p) (y : G.C) (τ : G.F →+* PadicAlgCl p) (μ : PadicAlgCl p)
    (hμ : ((minpoly G.F y).map τ).IsRoot μ) :
    ((minpoly G.F (sh G y)).map (τ.comp (IsCMField.complexConj G.F : G.F →+* G.F))).IsRoot μ := by sorry
