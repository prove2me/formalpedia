-- Prove2me | Theorems.hex_a0.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_of_nsmul_e87c46dc27e2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_of_nsmul_e87c46dc27e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:51.43724+00:00
-- url     : https://prove2.me/theorems/a07e7bbe-b502-5731-b588-4e6ce2cdb7aa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel ample V of nsmul e87c46dc27e2: P2 M Ground Theory Heights  Heights Hilbert Samuel ample V of nsmul e87c46dc27e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel ample V of nsmul e87c46dc27e2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel ample V of nsmul e87c46dc27e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanScheme.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanScheme.lean#L20-L29

import Mathlib
import Definitions.hex_54.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKleimanScheme
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_a9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsLast
import Definitions.hex_c3.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsSide
import Definitions.hex_55.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsExtra
import Definitions.hex_42.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKleimanScheme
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_of_nsmul_e87c46dc27e2 {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
    [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {N : K → ℤ} {q : ℕ} (hq : 1 ≤ q)
    (h : KH.AmpleV S V (q • N)) : KH.AmpleV S V N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ampleV_of_nsmul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_of_nsmul_e87c46dc27e2
