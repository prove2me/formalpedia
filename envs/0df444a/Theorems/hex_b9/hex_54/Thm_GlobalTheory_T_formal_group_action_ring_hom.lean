-- Prove2me | Theorems.hex_b9.hex_54.Thm_GlobalTheory_T_formal_group_action_ring_hom
-- name    : GlobalTheory.T.formal_group_action_ring_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:39:52.132157+00:00
-- url     : https://prove2.me/theorems/b954dd0c-d81c-57f4-b61f-15e1b81bf897
-- title:
--   T: formal group action ring hom
-- statement:
--   The T construction uses the formal group action ring hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FormalGroupActionRingHomStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FormalGroupActionRingHomStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1a.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalGroupActionRingHom
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_4b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalGroupActionRingHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formal_group_action_ring_hom : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), ∃ ρ : O →+* Matrix (Fin d) (Fin d) R, ∀ a, ρ a = rho B a := by sorry
