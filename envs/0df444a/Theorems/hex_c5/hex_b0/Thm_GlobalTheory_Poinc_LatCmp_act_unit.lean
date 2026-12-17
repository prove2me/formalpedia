-- Prove2me | Theorems.hex_c5.hex_b0.Thm_GlobalTheory_Poinc_LatCmp_act_unit
-- name    : GlobalTheory.Poinc.LatCmp.act_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:07.412178+00:00
-- url     : https://prove2.me/theorems/c5b021db-f829-5c01-a529-d272d410ea0e
-- title:
--   Lat Cmp: act unit
-- statement:
--   The Lat Cmp construction uses the act unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEquivOfSameCentre.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEquivOfSameCentre.lean#L16-L21

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_94.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiabelianModelProperOverThetaSetupStatement
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelledLatticeEquivOfCommonFibreStatement
import Definitions.hex_50.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEquivOfSameCentre
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.LatCmp

theorem GlobalTheory.Poinc.LatCmp.act_unit {Y : Type} [AddCommGroup Y] (a b : Fin 8) (w : Fin 8 → Y) :
    (fun i => ∑ j, (Matrix.of fun i' j' => if i' = a ∧ j' = b then (1 : ℤ) else 0) i j • w j) = Pi.single a (w b) := by sorry
