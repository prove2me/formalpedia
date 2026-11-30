-- Prove2me | Theorems.hex_98.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_mem_formRing_e0adf7e42c67
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_mem_formRing_e0adf7e42c67
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:18.203646+00:00
-- url     : https://prove2.me/theorems/9877c1ac-f1ca-54f5-b7d6-e7840b8e9dfe
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map mem form Ring e0adf7e42c67: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map mem form R
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map mem form Ring e0adf7e42c67 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map mem form Ring e0adf7e42c67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L72-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L72-L89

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_mem_formRing_e0adf7e42c67 (y : (Σ κ, ι κ) → Ω) (f : MRing ι) : mConeMap y f ∈ formRing y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsFinite».«mConeMap_mem_formRing» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_mem_formRing_e0adf7e42c67
