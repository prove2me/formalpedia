-- Prove2me | Theorems.hex_56.hex_17.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_proof_a69bd7dc53ad
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_proof_a69bd7dc53ad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:51.499143+00:00
-- url     : https://prove2.me/theorems/56179b1a-6c78-5ced-9124-d0a77bfc21a1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite proof a69bd7dc53ad: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite proof a69bd7dc53ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite proof a69bd7dc53ad construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Finite proof a69bd7dc53ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L102-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsFinite.lean#L102-L165

import Mathlib
import Definitions.hex_3c.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsFinite
import Definitions.hex_27.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralClosureFinite
import Definitions.hex_f4.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsFinite
import Theorems.hex_7b.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralClosureFinite_proof_f5b3b295a748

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_proof_a69bd7dc53ad (h : KH.CondStatement) : NmSectionsFinite.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsFinite».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsFinite_proof_a69bd7dc53ad
