-- Prove2me | Theorems.hex_c4.hex_2b.Thm_GlobalTheory_Relabel_actCompat_of_match
-- name    : GlobalTheory.Relabel.actCompat_of_match
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:44:42.683549+00:00
-- url     : https://prove2.me/theorems/c42bc8f8-9702-575d-a0ec-215375ce7278
-- title:
--   Relabel: act Compat of match
-- statement:
--   The Relabel construction uses the act Compat of match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PowerSeriesAlgebraicClosureCompatible.lean#L37-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PowerSeriesAlgebraicClosureCompatible.lean#L37-L131

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExtStatement
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_52.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionCoordinatesEqDegenerationSeriesStatement
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeriesStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionPolarizedCMObjectExtendsAlgClosedStatement
import Definitions.hex_67.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LiftValuationIntegralNormStatement
import Definitions.hex_fb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValuesStatement
import Definitions.hex_52.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespondStatement
import Definitions.hex_18.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValuesStatement
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLawsStatement
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegraStatement
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionActionInValuesStatement
import Definitions.hex_46.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionIsometryTwistByRootsOfDataIsoStatement
import Definitions.hex_09.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullTorsionIsometryOfTateIsoQStatement
import Definitions.hex_74.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisedRosatiGeneratorValuesMoveAlongIsoStatement
import Definitions.hex_0c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoValuesConstantOfSameCubeThetaStatement
import Definitions.hex_e1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompatStatement
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionLabelsActionCompatStatement
import Definitions.hex_dc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionQuotientActionCompatOfRosatiValuesStatement
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsCoordsRelabelledTwistedDataSeriesStatement
import Definitions.hex_e2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescendedTorsionIsometryThetaCoordinatesStatement
import Definitions.hex_55.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVROverPowerSeriesUniformiserStatement
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisedModelValuedExtensionStatement
import Definitions.hex_66.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionIsoOfLinearUniformisationTripleStatement
import Definitions.hex_63.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNormPull
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesAlgebraicClosureCompatible
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.Relabel

theorem GlobalTheory.Relabel.actCompat_of_match (hL : Laws) (hL2 : Laws2) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {D : Datum H} {l : Geo.Tor.Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O']
    [IsDomain O'] [IsLocalRing O'] [IsNoetherianRing O'] {b : O →+* O'} (a : ArcIn D l β O' b)
    {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C] [Algebra (FractionRing O') C]
    (hO : CExt O' ⊥ C) (A : Lift a C) {u : Cˣ} {r : ℕ → Cˣ} {o : Full D C} (M : Mdl o) (hTI : M.P.TorsionIso)
    {f : O' →+* M.W} {u₀ : M.W}
    (hint : A.ν.IntN) (hr : Roots u r) {n : ℕ} (hn : n.Prime) (ho : Odd n) (h1 : ‖(n : C)‖ = 1)
    {N' : NumD C} (ν' : NumOf M.P.D.toPre C N') (J : NumD.Iso (A.N.twist A.be u) N')
    (hX : ∀ (x : 𝓞 E) y, ν'.eX (J.e (A.arc.act x y)) = x • ν'.eX (J.e y))
    (hlab : ∀ j x (p : (A.N.twist A.be u).QT (n ^ j)) (q' : N'.QT (n ^ j)) p' z,
      TwRel A.be u (r (n ^ j)) (A.q _ x) p → q'.1.1.toAdd = J.e p.1.1.toAdd → J.Rel p.1.2 q'.1.2 → ν'.QPt p' q' →
      z.left = (o.I.ev (n ^ j) x).left ≫ M.φ → M.P.ToA C (n ^ j) p' z)
    {DW : DegPre M.W} [Module (𝓞 E) DW.X] (oW : letI := H.starRing; DW.OAct (𝓞 E)) (φ : _) (he : _) (w : _) (e : _)
    (νW : NumOf DW C (A.N.twist A.be u)) (hm : GlobalTheory.LN.Match a f u₀ DW oW φ he w e)
    (hA : ∀ x, (νW.eA x).left ≫ φ = (A.ν.eA x).left) (hg : GeoIso νW ν' J.toIso) :
    letI := H.starRing
    ActCompat A.ν a.oa ν' M.P.oD A.be u r J := by sorry
