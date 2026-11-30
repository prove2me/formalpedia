-- Prove2me | Theorems.hex_56.hex_a5.Thm_GlobalTheory_GlobEig_sh_aeval
-- name    : GlobalTheory.GlobEig.sh_aeval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:42.457676+00:00
-- url     : https://prove2.me/theorems/56a5946c-1f66-569a-8cfe-2a8d222eff47
-- title:
--   Glob Eig: sh aeval
-- statement:
--   The Glob Eig construction uses the sh aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L154-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L154-L164

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.GlobEig.sh_aeval (G : HTGroup p) (x : G.C) (P : G.F[X]) :
    sh G (aeval x P) = aeval (sh G x) (P.map (IsCMField.complexConj G.F : G.F →+* G.F)) := by sorry
