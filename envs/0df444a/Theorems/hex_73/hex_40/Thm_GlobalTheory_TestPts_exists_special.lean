-- Prove2me | Theorems.hex_73.hex_40.Thm_GlobalTheory_TestPts_exists_special
-- name    : GlobalTheory.TestPts.exists_special
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:49:57.834699+00:00
-- url     : https://prove2.me/theorems/73403f62-1061-59d8-901f-5201f8aefc07
-- title:
--   Test Pts: exists special
-- statement:
--   The Test Pts construction uses the exists special property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfMaximal.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfMaximal.lean#L16-L28

import Mathlib
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Theorems.hex_bc.hex_df.Thm_GlobalTheory_ShFam_Pad_GenId_exists_special
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.TestPts

theorem GlobalTheory.TestPts.exists_special {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
    (hpO : (p : O) ∈ maximalIdeal O) (B : Vert.Model O) (z : B.X) :
    ∃ x : B.X, z ⤳ x ∧ (p : B.X.residueField x) = 0 := by sorry
