-- Prove2me | Theorems.hex_d9.hex_cc.Thm_GlobalTheory_Heat_AbConst_exists_desc
-- name    : GlobalTheory.Heat.AbConst.exists_desc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:54:40.278385+00:00
-- url     : https://prove2.me/theorems/d9cc6d98-c302-5079-a01b-dcfc1ebc9686
-- title:
--   Ab Const: exists desc
-- statement:
--   The Ab Const construction uses the exists desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianPartConst.lean#L170-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianPartConst.lean#L170-L192

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_de.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqZeroOfValR
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRayQuotient
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_db.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartConst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_af.hex_e8.Thm_GlobalTheory_AbelianQuotient_exists_desc
import Theorems.hex_2c.hex_7f.Thm_GlobalTheory_CocycleGlue_exists_desc
import Theorems.hex_85.hex_e5.Thm_GlobalTheory_FlatQuotient_exists_desc
import Theorems.hex_6c.hex_dd.Thm_GlobalTheory_SemiRigid_exists_desc
import Theorems.hex_e8.hex_d2.Thm_GlobalTheory_UU_TQ_exists_desc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Heat GlobalTheory.Heat.AbConst
open GlobalTheory.KS.GlueDer
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X]
  {oa : Q.OAct O} (Y : Ray oa)

theorem GlobalTheory.Heat.AbConst.exists_desc (V : Q.P.A.left.Opens) (d : Fld Y.H.left) (D : R → R) (hd : IsLift Y.H D (Y.q.left ⁻¹ᵁ V) d)
    (hw : ∀ V' : Q.P.A.left.Opens, V' ≤ V → ∀ f, IsWt Y 0 (Y.q.left ⁻¹ᵁ V') f → IsWt Y 0 (Y.q.left ⁻¹ᵁ V') (d _ f)) :
    ∃ e : Fld Q.P.A.left, IsLift Q.P.A D V e ∧
      ∀ V', V' ≤ V → ∀ f, (Y.q.left.app V').hom (e V' f) = d _ ((Y.q.left.app V').hom f) := by sorry
