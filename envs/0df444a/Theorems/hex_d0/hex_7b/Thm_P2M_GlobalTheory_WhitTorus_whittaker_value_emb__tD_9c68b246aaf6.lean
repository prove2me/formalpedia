-- Prove2me | Theorems.hex_d0.hex_7b.Thm_P2M_GlobalTheory_WhitTorus_whittaker_value_emb__tD_9c68b246aaf6
-- name    : P2M_GlobalTheory_WhitTorus_whittaker_value_emb__tD_9c68b246aaf6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:03:24.359904+00:00
-- url     : https://prove2.me/theorems/d07b3f1c-7519-52e7-bd0d-d0947b6933c8
-- title:
--   P2 M Global Theory Whit Torus whittaker value emb  t D 9c68b246aaf6: P2 M Global Theory Whit Torus whittaker value emb  t D 9c68b246aaf6
-- statement:
--   The P2 M Global Theory Whit Torus whittaker value emb  t D 9c68b246aaf6 construction uses the P2 M Global Theory Whit Torus whittaker value emb  t D 9c68b246aaf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfNotAntitoneInt.lean#L142-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfNotAntitoneInt.lean#L142-L184

import Mathlib
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HasGammaX
import Definitions.hex_cc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniFormula
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaCellDecomposition
import Definitions.hex_73.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCellOfUnipotentIwahoriProduct
import Definitions.hex_75.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaCellsDisjointOffFinset
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_42.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfNotAntitoneInt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WhitTorus

theorem P2M_GlobalTheory_WhitTorus_whittaker_value_emb__tD_9c68b246aaf6 : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (m j n : ℕ)
    (hn : m + (j + 1) = n) (ψ : AddChar (w.adicCompletion E) ℂ),
    (∀ x : w.adicCompletion E, (∀ y ∈ Ov E w, ψ (x * y) = 1) ↔ x ∈ Ov E w) →
    ∀ (W : GL (Fin n) (w.adicCompletion E) → ℂ) (α : Fin n → ℂˣ),
    (∀ u ∈ unipB (w.adicCompletion E) (Fin n), ∀ g, W (u * g) = ψ (superDiag u) * W g) →
    (∀ g, ∀ k ∈ KGL w n, W (g * k) = W g) →
    (∀ ϖ, IsUnifV E w ϖ → ∀ i ≤ n, heckeVec (rightReg ℂ (GL (Fin n) (w.adicCompletion E)) ℂ) (KGL w n)
      (Tj ℂ n (Ov E w) ϖ i) W = satEig (qV E w) n (Finset.univ.val.map α) i • W) →
    ∀ ϖ : (w.adicCompletion E)ˣ, IsUnifV E w (ϖ : w.adicCompletion E) → ∀ a : Fin m → ℤ,
      W (emb₂ (w.adicCompletion E) (stdSum hn) (GlobalTheory.IwaCell.tD ϖ a, 1)) =
        if Antitone a ∧ ∀ i, 0 ≤ a i then
          GlobalTheory.JSW.sphW (qV E w) (fun i => (α i : ℂ)) (GlobalTheory.JSW.padTo (Nat.le.intro hn) fun i => (a i).toNat) * W 1
        else 0 := by sorry

alias «GlobalTheory».«WhitTorus».«whittaker_value_emb₂_tD» := P2M_GlobalTheory_WhitTorus_whittaker_value_emb__tD_9c68b246aaf6
