-- Prove2me | Theorems.hex_4c.hex_4a.Thm_UpperTheory_WildA_tabBd
-- name    : UpperTheory.WildA.tabBd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:15:05.717279+00:00
-- url     : https://prove2.me/theorems/4c4add2b-e732-57e4-bd9e-56e3daca0c9d
-- title:
--   Wild A: tab Bd
-- statement:
--   The Wild A construction uses the tab Bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/WildJets/TabBd.lean#L10-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/WildJets/TabBd.lean#L10-L52

import Mathlib
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_b7.hex_75.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_CmbIop
import Definitions.hex_4b.hex_3d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_CmbJet
import Definitions.hex_b4.hex_ad.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_TabBd
import Theorems.hex_2d.hex_cf.Thm_Formalism_BasicNotions_DGamMink_padicValNat
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators

theorem UpperTheory.WildA.tabBd :
    ∀ (D : D7), Inp D → ∀ (S : Finset ℕ) (dl : ℕ → ℝ), Letters D S dl → ∀ (cc : Ideal (𝓞 D.host.K)), cc = ⊤ → ∀ (δ t0 : ℂ), Crv D cc δ →
      GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (a b : ℕ) (e0 : VC D a b → ℂ), oddE0 D cc δ t0 a b e0 →
      ∀ (Ls : Submodule (𝓞 D.host.E) (Fin a → D.host.E)) (Lt : Submodule (𝓞 D.host.E) (Fin b → D.host.E)), SD D Ls → SD D Lt →
      ∀ (l : ℕ) [Fact l.Prime], EqAt D l Ls (stdL D a) → EqAt D l Lt (stdL D b) → ∀ k : ℕ, 0 < k → (l ∣ k → SplitIn D l) →
      ∀ (κ : ℂ) (n g : ℕ) (r : Fin n → Qbar) (s : Fin n → VC D a b), Mod1All κ → (∀ lam : Qbar →+* ℂ_[l], ‖lamC lam κ‖ = 1) →
      (∀ i, k • s i ∈ La D (tor0 D cc δ) Ls Lt) → (∀ i, IsIntegral ℤ ((k : Qbar) ^ g * r i)) →
      ∀ (lam : Qbar →+* ℂ_[l]) (mon : GL3Theta.Idx D a b →₀ ℕ),
        Term.Bd lam ((l : ℝ) ^ ((mon.degree : ℝ) * (dl l + (if l = D.host.d then 1 / 4 else 0) + (padicValNat l k : ℝ)) +
            (g : ℝ) * (padicValNat l k : ℝ)))
          (GL3Theta.applyAt0 D (MvPolynomial.monomial mon 1) fun z => κ * ∑ i, (r i : ℂ) *
            U D (tor0 D cc δ) (s i) (Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) a b) (La D (tor0 D cc δ) Ls Lt) e0) z) := by sorry
