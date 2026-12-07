-- Prove2me | Theorems.hex_80.hex_11.Thm_PositivityTheory_ThKEnd_Cusp_Key_two
-- name    : PositivityTheory.ThKEnd.Cusp.Key.two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:31:54.654117+00:00
-- url     : https://prove2.me/theorems/80118194-fbac-50e9-bc31-6e4f83f2b7fd
-- title:
--   Key: two
-- statement:
--   The Key construction uses the two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L597-L625
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ActsOfReads.lean#L597-L625

import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_5f.hex_f0.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ActsOfReads
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SplitFlip PositivityTheory.KCo
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d j : ℕ}
  {W : Spc F E d} {v : Pl F} {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}

theorem PositivityTheory.ThKEnd.Cusp.Key.two (hL : LocTwo) (h : IsSec σ t sec) (hd : W.J.det ≠ 0) (hJ : ∀ a b, σ (W.J b a) = -W.J a b) (hσ : ∀ x, σ (σ x) = x)
    {u u' : Matrix (Fin d) (Fin 2) E} (hu : IsFrame σ W u u') {χ Λ} (hΛ : IsWh (σ := σ) W u χ Λ) {ξ α S}
    (hS : IsLoc (n := n) (σ := σ) (W := W) t ξ α S) {φ} (hφ : φ ∈ SB _) {κ : ℂ} (e0 : φ = κ • oneO (Fv F v) n d)
    (hξ : ∀ x : (Fv F v)ˣ, ValuativeRel.valuation _ (x : Fv F v) = 1 → ξ x = 1) {ϖ : (Fv F v)ˣ} (hϖ : IsUnif ϖ) {c₀ : ℤ}
    (c1 : ∀ x, ValuativeRel.valuation _ x ≤ ValuativeRel.valuation _ ((ϖ ^ c₀ : (Fv F v)ˣ) : Fv F v) →
      χ.compAddMonoidHom (sA v sec) x = 1)
    (c2 : ∃ x, ValuativeRel.valuation _ x ≤ ValuativeRel.valuation _ ((ϖ ^ (c₀ - 1) : (Fv F v)ˣ) : Fv F v) ∧
      χ.compAddMonoidHom (sA v sec) x ≠ 1)
    {e : Fin 2 → Fin d} (he : Function.Injective e) {c : GL (Fin d) (Fv F v)} (hc : ∀ a i, c.1 a (e i) = t (u a i))
    (ci : IntM c.1) (ci' : IntM (c⁻¹).1) {k : ℕ → UA σ W.J} (hk : ∀ i, k i ∈ UAt σ W (evFin F v))
    (hk' : ∀ i, (cp t (k i)).1 * c.1 = c.1 * torus (e 0) (e 1) ((ϖ : Fv F v) ^ i)) {g : UA σ W.J} (gi : IntM (cp t g).1)
    (gi' : IntM (cp t g⁻¹).1) : ∃ x : ℂ, ∀ i, Λ (fun z => S φ (z * (k i * g))) =
      x * yy (GlobalTheory.SplitWeil.resCard (Fv F v)) (ξ ϖ * (GlobalTheory.SplitWeil.resCard (Fv F v) : ℂ) ^ ((n : ℤ) - d)) c₀ i := by sorry
