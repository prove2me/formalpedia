-- Prove2me | Theorems.hex_8e.hex_12.Thm_GlobalTheory_TorsionTauCompare_isAH_transport
-- name    : GlobalTheory.TorsionTauCompare.isAH_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:50:26.864282+00:00
-- url     : https://prove2.me/theorems/8e12b023-60f1-49bf-bcb5-54a7cecdb44f
-- title:
--   Torsion Tau Compare: is AH transport
-- statement:
--   The Torsion Tau Compare construction uses the is AH transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsRigTransport.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsRigTransport.lean#L102-L112

import Mathlib
import Definitions.hex_7e.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CanonicalTauPower
import Definitions.hex_18.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CanonicalPsiNormOne
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsRigTransport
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
open GlobalTheory GlobalTheory.TorsionTauCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj Matrix
variable {A : Over (Sp ℂ)} [GrpObj A] {L M : LB A.left} {g : ℕ}

theorem GlobalTheory.TorsionTauCompare.isAH_transport (hL : L.IsLB) (hM : M.IsLB) {w : LB.Iso L M} (hw : w.IsGen) (u : HolUnif A L g)
    {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (h : u.IsAH Hm χ) : (transport hL hM hw u).IsAH Hm χ := by sorry
