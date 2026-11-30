-- Prove2me | Theorems.hex_5f.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_of_homog_9b59c8dc256e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_of_homog_9b59c8dc256e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:23.519751+00:00
-- url     : https://prove2.me/theorems/5f7d3644-6772-5240-985e-4cd0e1aee36f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map of homog 9b59c8dc256e: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map of homog 9b59c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map of homog 9b59c8dc256e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map of homog 9b59c8dc256e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L34-L44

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_of_homog_9b59c8dc256e (y : (Σ κ, ι κ) → Ω) {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    mConeMap y g = monomial (expo d) (aeval y g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsFinite».«mConeMap_of_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_of_homog_9b59c8dc256e
