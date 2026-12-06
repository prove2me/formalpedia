-- Prove2me | Theorems.hex_b8.hex_35.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_clSum_eq_single
-- name    : PositivityTheory.Rg.Bc.ArchbcB.B.M4.clSum_eq_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:20:55.918259+00:00
-- url     : https://prove2.me/theorems/b83561d7-0beb-443d-a535-53e4b1830f9c
-- title:
--   M4: cl Sum eq single
-- statement:
--   The M4 construction uses the cl Sum eq single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/RelIndexNeZeroOfCompactOpen.lean#L157-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/RelIndexNeZeroOfCompactOpen.lean#L157-L176

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_23.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_RelIndexNeZeroOfCompactOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {G : Type} [Group G]

theorem PositivityTheory.Rg.Bc.ArchbcB.B.M4.clSum_eq_single (θ : G →* G) [TopologicalSpace G] (K : Subgroup G) (S : Set G) (wt f : G → ℂ) (δ0 : G)
    (hS0 : ∀ g : G, g⁻¹ * δ0 * θ g ∈ S)
    (hinv : ∀ g : G, wt (g⁻¹ * δ0 * θ g) * twOrb θ K (g⁻¹ * δ0 * θ g) f = wt δ0 * twOrb θ K δ0 f)
    (hone : ∀ c : TwCl θ, c.rep ∈ S → wt c.rep * twOrb θ K c.rep f ≠ 0 → ∃ g : G, c.rep = g⁻¹ * δ0 * θ g) :
    clSum θ K S wt f = wt δ0 * twOrb θ K δ0 f := by sorry
