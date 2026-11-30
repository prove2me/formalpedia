-- Prove2me | Theorems.hex_56.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRankBound_proof_56ecd08adb0e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRankBound_proof_56ecd08adb0e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:21:56.973235+00:00
-- url     : https://prove2.me/theorems/5618485e-ba15-5342-b969-e5ad1ac0718b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rank Bound proof 56ecd08adb0e: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rank Bound proof 56ecd08adb0e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rank Bound proof 56ecd08adb0e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rank Bound proof 56ecd08adb0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRankBound.lean#L35-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRankBound.lean#L35-L131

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRankBound_proof_56ecd08adb0e (h₁ : NmSectionsFinite.Statement) (h₂ : SecMRankBound.Statement) :
    NmSectionsRankBound.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsRankBound».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRankBound_proof_56ecd08adb0e
