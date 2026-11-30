-- Prove2me | Theorems.hex_be.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_quotMap_smul_ffeb75ab52ec
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_quotMap_smul_ffeb75ab52ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:14:42.783477+00:00
-- url     : https://prove2.me/theorems/be8d7aed-dfbb-5e37-8eb9-24df0db30866
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict quot Map smul ffeb75ab52ec: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict quot Map smul ffeb75ab52ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict quot Map smul ffeb75ab52ec construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict quot Map smul ffeb75ab52ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L52-L54

import Mathlib
import Definitions.hex_f6.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedRestrict
import Definitions.hex_7c.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedRestrict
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedRestrict
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V W : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_quotMap_smul_ffeb75ab52ec (hVW : V ≤ W) (s : S) (x : MRingOver S ι ⧸ V) :
    quotMap hVW (s • x) = s • quotMap hVW x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedRestrict».«quotMap_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_quotMap_smul_ffeb75ab52ec
