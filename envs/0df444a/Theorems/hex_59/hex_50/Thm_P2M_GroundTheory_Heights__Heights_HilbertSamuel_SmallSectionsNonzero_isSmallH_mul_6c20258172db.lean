-- Prove2me | Theorems.hex_59.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_mul_6c20258172db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_mul_6c20258172db
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:32.673833+00:00
-- url     : https://prove2.me/theorems/59502c25-e170-521a-b788-0a1321c60825
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Small H mul 6c20258172db: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Small H mul 6c202581
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Small H mul 6c20258172db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Small H mul 6c20258172db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L208-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L208-L270

import Mathlib
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_mul_6c20258172db {y : (Σ k, ι k) → Ω} {A : HermLine ι} {n m : ℕ} {s t : Ω}
    (hs : s ∈ chartLat y A.a n) (ht : t ∈ chartLat y A.a m)
    (hbs : IsSmallH (mCoordIdeal y) y A n s) (hbt : IsSmallH (mCoordIdeal y) y A m t) :
    IsSmallH (mCoordIdeal y) y A (n + m) (s * t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsNonzero».«isSmallH_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_mul_6c20258172db
