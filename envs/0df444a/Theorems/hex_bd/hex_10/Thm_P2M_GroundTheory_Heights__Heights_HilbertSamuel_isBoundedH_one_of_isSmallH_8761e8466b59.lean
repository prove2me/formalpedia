-- Prove2me | Theorems.hex_bd.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_one_of_isSmallH_8761e8466b59
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_one_of_isSmallH_8761e8466b59
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:42.561179+00:00
-- url     : https://prove2.me/theorems/bd100b74-c7b8-5b8d-80a9-4210de05abad
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded H one of is Small H 8761e8466b59: P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded H one of is Small H 8761e8466b59
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded H one of is Small H 8761e8466b59 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded H one of is Small H 8761e8466b59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSectionRing.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSectionRing.lean#L36-L41

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_one_of_isSmallH_8761e8466b59 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type}
    [Field Ω] {P : Ideal (MRing ι)} {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {s : Ω}
    (h : IsSmallH P y A τ s) : IsBoundedH P y A τ 1 s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isBoundedH_one_of_isSmallH» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_one_of_isSmallH_8761e8466b59
