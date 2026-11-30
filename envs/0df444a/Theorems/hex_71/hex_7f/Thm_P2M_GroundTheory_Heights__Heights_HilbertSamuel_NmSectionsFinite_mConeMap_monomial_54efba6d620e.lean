-- Prove2me | Theorems.hex_71.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_monomial_54efba6d620e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_monomial_54efba6d620e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:22.684487+00:00
-- url     : https://prove2.me/theorems/717f6fe4-b60d-5f9c-a43d-0c3243ebbb33
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map monomial 54efba6d620e: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map monomial 54efba
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map monomial 54efba6d620e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite m Cone Map monomial 54efba6d620e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L26-L32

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
omit [Fintype K] [∀ κ, Fintype (ι κ)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_monomial_54efba6d620e (y : (Σ κ, ι κ) → Ω) (μ : (Σ κ, ι κ) →₀ ℕ) (r : ℤ) :
    mConeMap y (monomial μ r) = monomial (μ.mapDomain Sigma.fst) (aeval y (monomial μ r)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsFinite».«mConeMap_monomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_mConeMap_monomial_54efba6d620e
