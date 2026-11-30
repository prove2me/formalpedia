-- Prove2me | Theorems.hex_6b.hex_77.Thm_GroundTheory_Automorphic_conj_unipotentOfCoords
-- name    : GroundTheory.Automorphic.conj_unipotentOfCoords
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:14.12073+00:00
-- url     : https://prove2.me/theorems/6b778c3a-d28f-5105-b18f-fb31abb20ae3
-- title:
--   Automorphic: conj unipotent Of Coords
-- statement:
--   The Automorphic construction uses the conj unipotent Of Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L325-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaSubgroups.lean#L325-L342

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]

theorem GroundTheory.Automorphic.conj_unipotentOfCoords (a : PosDiag n) (v : StrictUpperIndex n → 𝕜) :
    diagPosOf a * unipotentOfCoords v * (diagPosOf a)⁻¹ =
      unipotentOfCoords (fun p => ((a.1 p.1.1 / a.1 p.1.2 : ℝ) : 𝕜) * v p) := by sorry
