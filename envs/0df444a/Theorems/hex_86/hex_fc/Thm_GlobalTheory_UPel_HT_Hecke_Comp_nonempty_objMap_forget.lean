-- Prove2me | Theorems.hex_86.hex_fc.Thm_GlobalTheory_UPel_HT_Hecke_Comp_nonempty_objMap_forget
-- name    : GlobalTheory.UPel.HT.Hecke.Comp.nonempty_objMap_forget
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:18.698791+00:00
-- url     : https://prove2.me/theorems/86fc2ef6-d045-5035-86c6-74a8efcc3709
-- title:
--   Comp: nonempty obj Map forget
-- statement:
--   The Comp construction uses the nonempty obj Map forget property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorInverseHeckeTranslatesForgetLevel.lean#L116-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorInverseHeckeTranslatesForgetLevel.lean#L116-L207

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_91.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentHomQuotientGaloisGroupScheme
import Definitions.hex_aa.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackProdInjectiveBirigidifiedGaloisIsogenyStatement
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSubFiniteFree
import Definitions.hex_c7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreMulKTorsorHarrisTaylorStatement
import Definitions.hex_dc.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedPullbackMulPairIsoTensorPowSqStatement
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorInverseHeckeTranslatesForgetLevel
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.Comp

theorem GlobalTheory.UPel.HT.Hecke.Comp.nonempty_objMap_forget : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (g g' : D.La →ₗ[D.O] D.La) (c c' k N : ℕ), k.Coprime p → 3 ≤ N → N.Coprime p → (∀ x, g (g' x) = k • x) → (∀ x, g' (g x) = k • x) → c * c' = k ^ 2 → ∀ (hc : (N * k * k).Coprime p) (S : Scheme.{0}) (s : S ⟶ Sp R) (o : Obj b (N * k * k) s) (o₁ : Obj b (N * k) s) (o₂ : Obj b N s) (ψ₁ : o.A ⟶ o₁.A) (ψ₂ : o₁.A ⟶ o₂.A), IsHecke g' c' k (N * k) o o₁ ψ₁ → IsHecke g c k N o₁ o₂ ψ₂ → Nonempty (ObjMap (o.forget N ⟨k * k, by ring⟩ hc) o₂ (𝟙 S)) := by sorry
