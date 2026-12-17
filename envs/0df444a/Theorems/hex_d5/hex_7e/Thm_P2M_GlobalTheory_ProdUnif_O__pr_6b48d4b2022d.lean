-- Prove2me | Theorems.hex_d5.hex_7e.Thm_P2M_GlobalTheory_ProdUnif_O__pr_6b48d4b2022d
-- name    : P2M_GlobalTheory_ProdUnif_O__pr_6b48d4b2022d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:44:15.135285+00:00
-- url     : https://prove2.me/theorems/d57e268d-e518-5621-b1be-967d43414672
-- title:
--   P2 M Global Theory Prod Unif O  pr 6b48d4b2022d: P2 M Global Theory Prod Unif O  pr 6b48d4b2022d
-- statement:
--   The P2 M Global Theory Prod Unif O  pr 6b48d4b2022d construction uses the P2 M Global Theory Prod Unif O  pr 6b48d4b2022d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBoxGenOfSection.lean#L329-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBoxGenOfSection.lean#L329-L339

import Mathlib
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProdUnif
import Definitions.hex_20.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductDegenerationDataSum
import Definitions.hex_8f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsFunctional
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
open GlobalTheory GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R]

theorem P2M_GlobalTheory_ProdUnif_O__pr_6b48d4b2022d {D D₁ : DegPre R} {p : D.P.A ⟶ D₁.P.A} [IsMonHom p] {q : D.X → D₁.X} (hc : ∀ x, D.c x ≫ p = D₁.c (q x))
    {T T₁ : Over (Sp R)} {P : T ⟶ D.P.A} {P₁ : T₁ ⟶ D₁.P.A} {ρ : T ⟶ T₁} (hp : P ≫ p = ρ ≫ P₁) (x : D.X) (κ : Fin 4) :
    D.Oφ P x κ ≫ p.left = ρ.left ≫ D₁.Oφ P₁ (q x) κ := by sorry

alias «GlobalTheory».«ProdUnif».«Oφ_pr» := P2M_GlobalTheory_ProdUnif_O__pr_6b48d4b2022d
