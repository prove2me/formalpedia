-- Prove2me | Theorems.hex_54.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mapDomain_fst_apply_860aac87ce7d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mapDomain_fst_apply_860aac87ce7d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:18.717119+00:00
-- url     : https://prove2.me/theorems/54aa1ad4-a6a7-4bb4-ae77-296f5ac1f6a9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite map Domain fst apply 860aac87ce7d: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite map Domain fst apply 860a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite map Domain fst apply 860aac87ce7d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite map Domain fst apply 860aac87ce7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L18-L22

import Mathlib
import Definitions.hex_3c.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsFinite
import Definitions.hex_27.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralClosureFinite
import Definitions.hex_f4.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsFinite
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ κ, Fintype (ι κ)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mapDomain_fst_apply_860aac87ce7d (μ : (Σ κ, ι κ) →₀ ℕ) (κ : K) :
    μ.mapDomain Sigma.fst κ = ∑ i, μ ⟨κ, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsFinite».«mapDomain_fst_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mapDomain_fst_apply_860aac87ce7d
