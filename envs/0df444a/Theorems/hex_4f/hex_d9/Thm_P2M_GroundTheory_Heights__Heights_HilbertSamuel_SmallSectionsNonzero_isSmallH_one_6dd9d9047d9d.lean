-- Prove2me | Theorems.hex_4f.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_one_6dd9d9047d9d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_one_6dd9d9047d9d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:38.908858+00:00
-- url     : https://prove2.me/theorems/4fd9d637-50b8-5413-9fd6-42109513ddc9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Small H one 6dd9d9047d9d: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Small H one 6dd9d904
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Small H one 6dd9d9047d9d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Small H one 6dd9d9047d9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L198-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L198-L206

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_one_6dd9d9047d9d (y : (Σ k, ι k) → Ω) (A : HermLine ι) : IsSmallH (mCoordIdeal y) y A 0 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsNonzero».«isSmallH_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isSmallH_one_6dd9d9047d9d
