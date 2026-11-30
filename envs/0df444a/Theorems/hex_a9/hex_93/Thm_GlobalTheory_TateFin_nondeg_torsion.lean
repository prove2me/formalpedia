-- Prove2me | Theorems.hex_a9.hex_93.Thm_GlobalTheory_TateFin_nondeg_torsion
-- name    : GlobalTheory.TateFin.nondeg_torsion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:29:51.61082+00:00
-- url     : https://prove2.me/theorems/a9930612-aca9-5ba7-8f7c-2a33f62e5c04
-- title:
--   Tate Fin: nondeg torsion
-- statement:
--   The Tate Fin construction uses the nondeg torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeQuotientsNondegenerate.lean#L111-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeQuotientsNondegenerate.lean#L111-L213

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_03.hex_42.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_Transport
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateFin
open GlobalTheory.TateTop GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift ReciprocityTheory.Gal ReciprocityTheory.Neutral.Bridge
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.TateFin.nondeg_torsion [CompactSpace G] [ContinuousMul G] {χ : G →* ℤ_[l]ˣ}
    (hχ : Continuous fun g => (χ g : ℤ_[l]))
    (hT : ∀ (k : ℕ) (M : Type) [AddCommGroup M] [Module (ZMod (l ^ (k + 1))) M] [Finite M]
      [TopologicalSpace M] [DiscreteTopology M] (rho : Representation (ZMod (l ^ (k + 1))) G M)
      (hrho : ContAction rho), DualityFor (redChar χ (k + 1)) rho hrho)
    {X N D : Type} [AddCommGroup X] [AddCommGroup N] [AddCommGroup D] [Module ℤ_[l] D] [Finite X]
    [Finite N] (htor : ∀ a : D, ∃ r : ℕ, (l : ℤ_[l]) ^ r • a = 0) {n : ℕ}
    (hX : ∀ x : X, l ^ n • x = 0) (hN : ∀ y : N, l ^ n • y = 0) (a : G → X → X) (a' : G → N →+ N)
    (h1 : ∀ y, a' 1 y = y) (hm : ∀ g h y, a' (g * h) y = a' g (a' h y))
    (hlc : ∀ y, IsLocallyConstant fun g => a' g y) (β : X →+ N →+ D)
    (he : ∀ g x y, β (a g x) (a' g y) = (χ g : ℤ_[l]) • β x y) {s : D} (hs : s ≠ 0)
    (hβ1 : ∀ x, x ≠ 0 → ∃ y, β x y = s) (hβ2 : ∀ y, y ≠ 0 → ∃ x, β x y = s) :
    (∀ c : G → X, IsLocallyConstant c → (∀ g h, c (g * h) = c g + a g (c h)) →
      (∀ c' : G → N, IsLocallyConstant c' → (∀ g h, c' (g * h) = c' g + a' g (c' h)) →
        ∃ b : G → D, IsLocallyConstant b ∧ ∀ p : G × G, β (c p.1) (a' p.1 (c' p.2)) = cob χ b p) →
      ∃ x, ∀ g, c g = a g x - x) ∧
    (∀ c' : G → N, IsLocallyConstant c' → (∀ g h, c' (g * h) = c' g + a' g (c' h)) →
      (∀ c : G → X, IsLocallyConstant c → (∀ g h, c (g * h) = c g + a g (c h)) →
        ∃ b : G → D, IsLocallyConstant b ∧ ∀ p : G × G, β (c p.1) (a' p.1 (c' p.2)) = cob χ b p) →
      ∃ y, ∀ g, c' g = a' g y - y) := by sorry
