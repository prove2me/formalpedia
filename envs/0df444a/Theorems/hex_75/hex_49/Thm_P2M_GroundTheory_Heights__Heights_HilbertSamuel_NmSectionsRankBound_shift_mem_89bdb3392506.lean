-- Prove2me | Theorems.hex_75.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRankBound_shift_mem_89bdb3392506
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRankBound_shift_mem_89bdb3392506
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:25.69131+00:00
-- url     : https://prove2.me/theorems/75492c6f-16a0-58af-a3e3-53ff47d49eed
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rank Bound shift mem 89bdb3392506: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rank Bound shift mem 89bdb3392506
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rank Bound shift mem 89bdb3392506 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rank Bound shift mem 89bdb3392506 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRankBound.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRankBound.lean#L17-L33

import Mathlib
import Definitions.hex_45.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRankBound
import Definitions.hex_3c.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsFinite
import Definitions.hex_d4.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecMRankBound
import Definitions.hex_3e.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRankBound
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRankBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ κ, Fintype (ι κ)] {Ω : Type} [Field Ω]
omit [∀ κ, Fintype (ι κ)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRankBound_shift_mem_89bdb3392506 (y : (Σ κ, ι κ) → Ω) (c : ∀ κ, ι κ) (a a' : K → ℤ) (τ τ' : ℕ) (e : K → ℕ)
    (he : ∀ κ, (τ : ℤ) * a κ + e κ = τ' * a' κ) {s : Ω} (hs : s ∈ chartLatNm y a τ) :
    (∏ κ, y ⟨κ, c κ⟩ ^ e κ) * s ∈ chartLatNm y a' τ' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsRankBound».«shift_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRankBound_shift_mem_89bdb3392506
