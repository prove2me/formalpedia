-- Prove2me | Theorems.hex_6b.hex_fa.Thm_GlobalTheory_Poinc_LatCmp_eq_diag
-- name    : GlobalTheory.Poinc.LatCmp.eq_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:20.772326+00:00
-- url     : https://prove2.me/theorems/6bfa6b25-ff91-515b-b825-160f7cca44dd
-- title:
--   Lat Cmp: eq diag
-- statement:
--   The Lat Cmp construction uses the eq diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEquivOfSameCentre.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEquivOfSameCentre.lean#L23-L33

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

theorem GlobalTheory.Poinc.LatCmp.eq_diag {Y Y' : Type} [AddCommGroup Y] [AddCommGroup Y'] (θ : (Fin 8 → Y) ≃+ (Fin 8 → Y'))
    (h : ∀ (E : Matrix (Fin 8) (Fin 8) ℤ) v, θ (fun a => ∑ b, E a b • v b) = fun a => ∑ b, E a b • θ v b)
    (v : Fin 8 → Y) (a : Fin 8) : θ v a = θ (Pi.single 0 (v a)) 0 := by sorry
