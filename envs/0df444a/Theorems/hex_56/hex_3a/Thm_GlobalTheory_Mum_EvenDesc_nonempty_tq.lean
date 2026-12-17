-- Prove2me | Theorems.hex_56.hex_3a.Thm_GlobalTheory_Mum_EvenDesc_nonempty_tq
-- name    : GlobalTheory.Mum.EvenDesc.nonempty_tq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:56:40.942117+00:00
-- url     : https://prove2.me/theorems/563a6a9e-8c62-5654-892d-477e6b5663cf
-- title:
--   Even Desc: nonempty tq
-- statement:
--   The Even Desc construction uses the nonempty tq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvenCubicalTrivialisationDescendedClosedTorus.lean#L293-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvenCubicalTrivialisationDescendedClosedTorus.lean#L293-L390

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_4e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisationDataIsEvenCubicalOnClosedFibreStatement
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeHomEqOfKerLeOfNilpotentReductionStatement
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusHomEqOfNilpotentStatement
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenOnTorusDescendsAlongLocalHomStatement
import Definitions.hex_be.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusExtensionDescends
import Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
import Definitions.hex_0c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRResidueGaloisAutomorphisms
import Definitions.hex_2c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtDatumOfSplitTorusExtension
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SplitTorusHomPullbackLocalTrivial
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_7e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTrivialisationDescendedClosedTorus
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.EvenDesc
set_option maxHeartbeats 800000

theorem GlobalTheory.Mum.EvenDesc.nonempty_tq {R R' : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing R'] [IsDomain R'] [IsLocalRing R']
    {ρ : R →+* R'} (hfin : ρ.Finite) (hgal : IsGal ρ) {D : DegData R (maximalIdeal R)}
    {D' : DegData R' (maximalIdeal R')} {hD : IsPullDeg ρ D.toPre D'.toPre} {A' : PolAV (Sp (FractionRing R'))}
    {G' : Over (Sp R')} [GrpObj G'] [IsCommMonObj G'] {U' : Unif (maximalIdeal R') D' A' G'} (a : GalAct ρ hD U')
    {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {β : G'.left ⟶ G.left} (hβ : IsGrpPullback G' G (spMap ρ) β)
    (hinv : ∀ σ, a.act σ ≫ β = β) : Nonempty (GlobalTheory.UU.TQ (thickObj R (maximalIdeal R) 0 G) D'.toPre.X) := by sorry
