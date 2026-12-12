-- Prove2me | Theorems.hex_bd.hex_70.Thm_GlobalTheory_ProdUnif_rel_alg
-- name    : GlobalTheory.ProdUnif.rel_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:50:33.647635+00:00
-- url     : https://prove2.me/theorems/bd70e686-6669-5bed-859d-f75249d006de
-- title:
--   Prod Unif: rel alg
-- statement:
--   The Prod Unif construction uses the rel alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBoxGenOfSection.lean#L223-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBoxGenOfSection.lean#L223-L231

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

theorem GlobalTheory.ProdUnif.rel_alg {U K : Type} [CommGroup U] [Fintype K] (ε : K → ℤ) (oM oL W W₁ W₂ : K → U)
    (Q : ∀ k, oM k * W k = W₁ k * W₂ k * oL k) {vM vM₁ vM₂ vL vL₁ vL₂ : U}
    (HM : (∏ k, oM k ^ ε k) * vM = vM₁ * vM₂) (HL : (∏ k, oL k ^ ε k) * vL = vL₁ * vL₂)
    (H₁ : vM₁ = (∏ k, W₁ k ^ ε k) * vL₁) (H₂ : vM₂ = (∏ k, W₂ k ^ ε k) * vL₂) : vM = (∏ k, W k ^ ε k) * vL := by sorry
