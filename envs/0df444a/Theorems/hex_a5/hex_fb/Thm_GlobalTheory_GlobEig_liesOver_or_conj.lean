-- Prove2me | Theorems.hex_a5.hex_fb.Thm_GlobalTheory_GlobEig_liesOver_or_conj
-- name    : GlobalTheory.GlobEig.liesOver_or_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:52.61691+00:00
-- url     : https://prove2.me/theorems/a5fb2d23-1f08-53da-8efa-bb6d0ab462b8
-- title:
--   Glob Eig: lies Over or conj
-- statement:
--   The Glob Eig construction uses the lies Over or conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L184-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L184-L261

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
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

theorem GlobalTheory.GlobEig.liesOver_or_conj (G : HTGroup p) (τ : G.F →+* PadicAlgCl p) :
    LiesOver G.Kq G.u τ ∨ LiesOver G.Kq G.u (τ.comp (IsCMField.complexConj G.F : G.F →+* G.F)) := by sorry
