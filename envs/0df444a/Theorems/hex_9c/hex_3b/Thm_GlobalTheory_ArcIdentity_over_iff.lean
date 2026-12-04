-- Prove2me | Theorems.hex_9c.hex_3b.Thm_GlobalTheory_ArcIdentity_over_iff
-- name    : GlobalTheory.ArcIdentity.over_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:19:02.888539+00:00
-- url     : https://prove2.me/theorems/9c3b290f-f311-5af1-b5ed-f17bd87f9541
-- title:
--   Arc Identity: over iff
-- statement:
--   The Arc Identity construction uses the over iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaSeriesIdentityPrincipleComplexPoints.lean#L119-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaSeriesIdentityPrincipleComplexPoints.lean#L119-L157

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaPointComplexDegenerationSmallStatement
import Definitions.hex_38.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRingHomComplexOfCountableOfRelations
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
import Definitions.hex_0f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcFOver
import Definitions.hex_57.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AevalArcTxEqZero
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_32.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSeriesIdentityPrincipleComplexPoints
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory GlobalTheory.ArcIdentity
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {R : Type} [CommRing R] [IsDomain R] {F : Type} [Field F] [Algebra (FractionRing R) F]
  {R' : Type} [CommRing R'] [IsDomain R'] {F' : Type} [Field F'] [Algebra (FractionRing R') F']

theorem GlobalTheory.ArcIdentity.over_iff {f : F →+* F'} {A : ArcF D R F} {A' : ArcF D R' F'} (h : A.Over f A') :
    ∃ e : A.N.X ≃+ A'.N.X, ∀ (k : ℕ) (β : A.N.Form k) (β' : A'.N.Form k), (∀ y z, β.be y z = β'.be (e y) (e z)) →
      (A.Bal β ↔ A'.Bal β') ∧ ∀ m : ℕ, Odd m → ∀ (G : MvPolynomial D.La (MvPolynomial (Fin 2) ℤ)) (d : ℕ),
        G.IsHomogeneous d →
        (MvPolynomial.aeval (fun x => A.N.arcTx β.be m (A.q _ x))
            (MvPolynomial.map (cf (A.I.ζ (m ^ 2) : F) A.ρ) G) = 0 ↔
          MvPolynomial.aeval (fun x => A'.N.arcTx β'.be m (A'.q _ x))
            (MvPolynomial.map (cf (A'.I.ζ (m ^ 2) : F') A'.ρ) G) = 0) := by sorry
