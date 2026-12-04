-- Prove2me | Theorems.hex_a8.hex_53.Thm_GlobalTheory_SymLevelDescent_level_descend
-- name    : GlobalTheory.SymLevelDescent.level_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:21:16.913778+00:00
-- url     : https://prove2.me/theorems/a8538171-6ec6-5ad1-ada5-91b8a55b2342
-- title:
--   Sym Level Descent: level descend
-- statement:
--   The Sym Level Descent construction uses the level descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsPrimitiveRootUnitOnIff.lean#L85-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsPrimitiveRootUnitOnIff.lean#L85-L141

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_5f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleTrivialIsoDescendField
import Definitions.hex_1a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetryHypothesisSpreadFromGenericFibre
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SymLevelDescent
open GlobalTheory.ThetaDescent

theorem GlobalTheory.SymLevelDescent.level_descend {K₀ K : Type} [Field K₀] [Field K] (i : K₀ →+* K) (Q : Out.PolAV (Sp K))
    (A₀ : Over (Sp K₀)) [GrpObj A₀] (hab : IsAbelianScheme A₀) (hdim : SmoothOfRelativeDimension Q.g A₀.hom)
    (L₀ : LB A₀.left) (hL : L₀.IsLB) (hr : Out.Rigidified A₀ L₀) (hs : Out.Sym A₀ L₀) (hamp : Out.RelAmple A₀ L₀)
    (hk : Out.KTriv A₀ L₀) {φ : Q.A.left ⟶ A₀.left} (hp : IsGrpPullback Q.A A₀ (spMap i) φ)
    (hw : LBIso Q.L (L₀.pull φ)) (k : ℕ) (z : K₀ˣ) (t : Out.Level Q k (unitOn (Units.map i.toMonoidHom z)))
    (pt₀ : Fin (2 * Q.g) → (Out.baseOver (Sp K₀) ⟶ A₀)) (hpt : ∀ a, (t.pt a).left ≫ φ = spMap i ≫ (pt₀ a).left) :
    Nonempty (Out.Level ⟨A₀, hab, Q.g, hdim, L₀, hL, hr, hs, hamp, hk⟩ k (unitOn z)) := by sorry
