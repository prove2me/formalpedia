-- Prove2me | Theorems.hex_d2.hex_ed.Thm_GlobalTheory_CurveRootGeometry_QuotDeg_subDegs_freeModule_nonpos
-- name    : GlobalTheory.CurveRootGeometry.QuotDeg.subDegs_freeModule_nonpos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:27.826566+00:00
-- url     : https://prove2.me/theorems/d2edc7ed-d3ee-5c28-b731-4b37f5d129ce
-- title:
--   Quot Deg: sub Degs free Module nonpos
-- statement:
--   The Quot Deg construction uses the sub Degs free Module nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L65-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubDegsFreeModuleNonpos.lean#L65-L80

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_08.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubDegsFreeModuleNonpos
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.QuotDeg
open GlobalTheory.QCoh (IsFiniteQC)
variable {k : Type} [Field k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]

theorem GlobalTheory.CurveRootGeometry.QuotDeg.subDegs_freeModule_nonpos (hC : IsProjCurve k C) (r : ℕ) :
    ∀ d ∈ subDegs k (QCoh.freeModule C (Fin r)), d ≤ 0 := by sorry
