-- Prove2me | Theorems.hex_7e.hex_74.Thm_PositivityTheory_LocalTateOrthogonality_Bk_card_H0_twisted_dual
-- name    : PositivityTheory.LocalTateOrthogonality.Bk.card_H0_twisted_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:17:45.471566+00:00
-- url     : https://prove2.me/theorems/7e74f3d4-e7a7-48bc-bd9f-97bc39e26040
-- title:
--   Bk: card H0 twisted dual
-- statement:
--   The Bk construction uses the card H0 twisted dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/CardH0TwistedDual.lean#L12-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/CardH0TwistedDual.lean#L12-L51

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_41.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesMulInvariantsDiscrete
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_ad.hex_20.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_CardH0TwistedDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk

theorem PositivityTheory.LocalTateOrthogonality.Bk.card_H0_twisted_dual (N : ℕ) [NeZero N] (G G' : Type) [Group G] [TopologicalSpace G] [Group G']
    (φ : G' ≃* G)
    (M : Type) [AddCommGroup M] [Module (ZMod N) M] [Finite M] (χ : G →* (ZMod N)ˣ)
    (rho : Representation (ZMod N) G M) (a : G' → M →+ M) (ha : ∀ g m, rho g m = a (φ.symm g) m)
    (W' : Type) [AddCommGroup W'] [Finite W'] (a' : G' → W' →+ W') (P : M →+ W' →+ ZMod N)
    (hl : ∀ x, (∀ y, P x y = 0) → x = 0) (hr : ∀ y, (∀ x, P x y = 0) → y = 0)
    (he : ∀ g x y, P (a g x) (a' g y) = (χ (φ g) : ZMod N) * P x y) :
    Nat.card (ReciprocityTheory.Gal.H0 ((ReciprocityTheory.Gal.twDual χ rho).comp (MonoidHom.id G))) =
      Nat.card {y : W' // ∀ g, a' g y = y} := by sorry
