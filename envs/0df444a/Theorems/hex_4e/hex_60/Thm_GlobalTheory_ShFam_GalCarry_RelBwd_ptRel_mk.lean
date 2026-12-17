-- Prove2me | Theorems.hex_4e.hex_60.Thm_GlobalTheory_ShFam_GalCarry_RelBwd_ptRel_mk
-- name    : GlobalTheory.ShFam.GalCarry.RelBwd.ptRel_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:53:39.819644+00:00
-- url     : https://prove2.me/theorems/4e6025a0-1a0f-56b3-b954-58f535289387
-- title:
--   Rel Bwd: pt Rel mk
-- statement:
--   The Rel Bwd construction uses the pt Rel mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusPointRelationConverse.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusPointRelationConverse.lean#L19-L25

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_29.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePointFramesTriangularComponent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_63.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusPointRelationConverse
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts
  GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.RelBwd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.ShFam.GalCarry.RelBwd.ptRel_mk {Z : Model Xo c β} (T : Tw Z) {F : Type} [Field F] {e : F ≃+* c.F} (C C' : FlagCpt Z e) {K : Type}
    [Field K] (p : Sp K ⟶ C.Y.X) (p' : Sp K ⟶ C'.Y.X) (χ : c.F →+* K) {y y' : Sp K ⟶ Z.X}
    (hy : y = p ≫ C.π ≫ genι Z) (hy' : y' = p' ≫ C'.π ≫ genι Z) (f : EigFrame Z χ y) (f' : EigFrame Z χ y')
    (h1 : p' ≫ C'.π = p ≫ C.π ≫ T.g.hom) (hs : p ≫ C.π ≫ genStr Z = spMap χ) (hP : T.Push f f')
    (hc : C.Carries p f) (hc' : C'.Carries p' f') : T.PtRel C C' p p' := by sorry
