-- Prove2me | Theorems.hex_95.hex_f7.Thm_GlobalTheory_T_exists_dvr_lift_of_geometric_point
-- name    : GlobalTheory.T.exists_dvr_lift_of_geometric_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:54:08.457824+00:00
-- url     : https://prove2.me/theorems/95f75666-8e6b-5d76-963c-9f869de25b24
-- title:
--   T: exists dvr lift of geometric point
-- statement:
--   The T construction uses the exists dvr lift of geometric point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrLiftOfGeometricPointStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrLiftOfGeometricPointStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLiftOfGeometricPoint
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
import Definitions.hex_ce.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLiftOfGeometricPointStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_dvr_lift_of_geometric_point : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Z : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Z.X), ∃ (T : Formalism.L2.Pj.CDVR) (χ : Sp T.V ⟶ Z.X) (y : Sp T.Fr ⟶ Xo.XF c) (ι : IsLocalRing.ResidueField T.V →+* Ω), y ≫ Z.j = Out.jK T.V ≫ χ ∧ spMap ι ≫ spMap (IsLocalRing.residue T.V) ≫ χ = x := by sorry
