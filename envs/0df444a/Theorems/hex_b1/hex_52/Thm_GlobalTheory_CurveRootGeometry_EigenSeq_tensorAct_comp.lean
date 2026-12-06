-- Prove2me | Theorems.hex_b1.hex_52.Thm_GlobalTheory_CurveRootGeometry_EigenSeq_tensorAct_comp
-- name    : GlobalTheory.CurveRootGeometry.EigenSeq.tensorAct_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:02.049838+00:00
-- url     : https://prove2.me/theorems/b1524123-a61d-55c3-8f56-5c87572e0b0f
-- title:
--   Eigen Seq: tensor Act comp
-- statement:
--   The Eigen Seq construction uses the tensor Act comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionOfIso.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionOfIso.lean#L19-L27

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_34.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionOfIso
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
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.EigenSeq
variable {X : Scheme.{0}} {O : Type} [CommRing O] {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
  {κ : Type} {τ : κ → (O →+* k)}

theorem GlobalTheory.CurveRootGeometry.EigenSeq.tensorAct_comp {F G : X.Modules} {ρ : O →+* End F} {ρ' : O →+* End G} {φ : F ⟶ G}
    (h : IsEquivariant ρ ρ' φ) (x : TensorProduct ℤ k O) :
    act (tensorAct k ρ) x ≫ φ = φ ≫ act (tensorAct k ρ') x := by sorry
