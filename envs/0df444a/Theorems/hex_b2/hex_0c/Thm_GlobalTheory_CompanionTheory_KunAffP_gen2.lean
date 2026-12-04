-- Prove2me | Theorems.hex_b2.hex_0c.Thm_GlobalTheory_CompanionTheory_KunAffP_gen2
-- name    : GlobalTheory.CompanionTheory.KunAffP.gen2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:01:12.346671+00:00
-- url     : https://prove2.me/theorems/b20c8e8f-5497-5f93-bc23-1a51dc072903
-- title:
--   Kun Aff P: gen2
-- statement:
--   The Kun Aff P construction uses the gen2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L236-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L236-L256

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
variable {K : Type} [Field K] {X X' P : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.KunAffP.gen2 (hU : FormUniq) (hN : OmNat) (hL : FormLaws) (hC : FormCup)
    (q : X ⟶ Spec (CommRingCat.of K)) (q' : X' ⟶ Spec (CommRingCat.of K)) (p₁ : P ⟶ X) (p₂ : P ⟶ X')
    (w : p₂ ≫ q' = p₁ ≫ q) (V : X.Opens) (V' : X'.Opens) (W : P.Opens) (h₁ : W ≤ p₁ ⁻¹ᵁ V) (h₂ : W ≤ p₂ ⁻¹ᵁ V')
    (h : ∀ T, inU (p₁ ≫ q) W T → inU q V ((smS p₁ rfl).G.obj T))
    (h' : ∀ T, inU (p₁ ≫ q) W T → inU q' V' ((smS p₂ w).G.obj T))
    {a a' c : ℕ} (hc : a + a' = c) (eA : Om K (Sec q V) a →ₗ[K] HV q V a a) (eB : Om K (Sec q' V') a' →ₗ[K] HV q' V' a' a')
    (e₁ : Om K (Sec (p₁ ≫ q) W) a →ₗ[K] HV (p₁ ≫ q) W a a) (e₂ : Om K (Sec (p₁ ≫ q) W) a' →ₗ[K] HV (p₁ ≫ q) W a' a')
    (e₃ : Om K (Sec (p₁ ≫ q) W) c →ₗ[K] HV (p₁ ≫ q) W c c) (iA : IsOm q V a eA) (iB : IsOm q' V' a' eB)
    (i₁ : IsOm (p₁ ≫ q) W a e₁) (i₂ : IsOm (p₁ ≫ q) W a' e₂) (i₃ : IsOm (p₁ ≫ q) W c e₃)
    (g₀ : Sec q V) (g : Fin a → Sec q V) (k₀ : Sec q' V') (k : Fin a' → Sec q' V') :
    (pairU (p₁ ≫ q) (inU (p₁ ≫ q) W) hc).cup hc ((morV p₁ rfl a h).pull a (eA (form K g₀ g)))
      ((morV p₂ w a' h').pull a' (eB (form K k₀ k))) =
      e₃ (form K (secMap p₁ rfl V W h₁ g₀ * secMap p₂ w V' W h₂ k₀)
        (Fin.append (fun j => secMap p₁ rfl V W h₁ (g j)) (fun j => secMap p₂ w V' W h₂ (k j)) ∘ Fin.cast hc.symm)) := by sorry
