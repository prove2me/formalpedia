-- Prove2me | Theorems.hex_77.hex_ff.Thm_P2M_GlobalTheory_HeckeEx_hkMap_hkLift__47ad63836fc1
-- name    : P2M_GlobalTheory_HeckeEx_hkMap_hkLift__47ad63836fc1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:23.43971+00:00
-- url     : https://prove2.me/theorems/77ffaaa3-d62a-5941-91f5-87ce996a321e
-- title:
--   P2 M Global Theory Hecke Ex hk Map hk Lift  47ad63836fc1: P2 M Global Theory Hecke Ex hk Map hk Lift  47ad63836fc1
-- statement:
--   The P2 M Global Theory Hecke Ex hk Map hk Lift  47ad63836fc1 construction uses the P2 M Global Theory Hecke Ex hk Map hk Lift  47ad63836fc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HkLiftIsPullback.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HkLiftIsPullback.lean#L63-L65

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivHeckeKernelSchemePointsHeckeKernels
import Definitions.hex_af.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfIsGen
import Definitions.hex_2d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTransferPts
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_74.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HkLiftIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeEx
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {P : Ideal (𝓞 E)} {p i : ℕ}
variable (Z : Corr Xo P p i) {T : Type} [CommRing T] (h : Sp T ⟶ Z.Hk)
variable {h} {x x' : Sp T ⟶ Xo.X} (hx : x = h ≫ Z.π₁) (hx' : x' = h ≫ Z.π₂)

theorem P2M_GlobalTheory_HeckeEx_hkMap_hkLift__47ad63836fc1 : hkMap Z hx hx' ≫ hkLift₂ Z h hx' = hkLift Z h hx ≫ Z.ψ.left := by sorry

alias «GlobalTheory».«HeckeEx».«hkMap_hkLift₂» := P2M_GlobalTheory_HeckeEx_hkMap_hkLift__47ad63836fc1
