-- Prove2me | Theorems.hex_79.hex_0d.Thm_GlobalTheory_MBLow_JetUniq_le_toProd
-- name    : GlobalTheory.MBLow.JetUniq.le_toProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T05:25:32.280629+00:00
-- url     : https://prove2.me/theorems/790dd969-da83-5de7-b4fc-9d4a411e3ea9
-- title:
--   Jet Uniq: le to Prod
-- statement:
--   The Jet Uniq construction uses the le to Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsJetsChangeSectionBasis.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsJetsChangeSectionBasis.lean#L143-L149

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_26.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleScaleSectionPowEight
import Definitions.hex_87.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSnd
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsJetsChangeSectionBasis
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.JetUniq
open GlobalTheory.MBLow.ScaleJet
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]

theorem GlobalTheory.MBLow.JetUniq.le_toProd {L : LB A.left} {i : L.ι} (h : ⊤ ≤ eSec A ⁻¹ᵁ L.U i) :
    ⊤ ≤ eSec A ⁻¹ᵁ toProd A ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => (snd (baseOver (Sp R)) A).left) fun _ => i := by sorry
