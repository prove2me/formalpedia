-- Prove2me | Theorems.hex_61.hex_e3.Thm_GlobalTheory_RescaleMatch_genRel_rescale
-- name    : GlobalTheory.RescaleMatch.genRel_rescale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:10:12.038628+00:00
-- url     : https://prove2.me/theorems/61e3eff4-9aba-5564-92b9-8871bad519cc
-- title:
--   Rescale Match: gen Rel rescale
-- statement:
--   The Rescale Match construction uses the gen Rel rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcDatumPullbackRescaledMatches.lean#L16-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ArcDatumPullbackRescaledMatches.lean#L16-L42

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPsiOnBasicOpen
import Definitions.hex_e9.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumPullbackRescaledMatches
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.RescaleMatch

theorem GlobalTheory.RescaleMatch.genRel_rescale {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'}
    {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg f D D') (q : D'.X → (FractionRing R')ˣ) (F : Type) [Field F]
    [Algebra (FractionRing R') F] [Algebra (FractionRing R) F]
    (hF : ∀ x, algebraMap (FractionRing R) F (algebraMap R _ x) = algebraMap (FractionRing R') F (algebraMap R' _ (f x)))
    (x : D'.X) :
    GenRel hD.w (LB.pullGen _ _ _ ((TauTwist.rescale D' q).psi x) (jFK (R := R') F))
      (LB.pullGen _ _ _ (D.psi (hD.xe x)) (jFK (R := R) F)) (algebraMap (FractionRing R') F (q x)) := by sorry
