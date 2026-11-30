-- Prove2me | Theorems.hex_aa.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_smul_fb9141a330bb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_smul_fb9141a330bb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:05:18.203569+00:00
-- url     : https://prove2.me/theorems/aad2b2d0-d935-4bb7-8eb5-f9c976987243
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res smul fb9141a330bb: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res smul fb9141a330bb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res smul fb9141a330bb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cell Res smul fb9141a330bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L36-L40

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_smul_fb9141a330bb {V : Ideal (MRingOver S ι)} {J I : ∀ k, Finset (ι k)}
    (h : KH.cellMon S J ≤ KH.cellMon S I) (s : S) (x : LocalizedModule (KH.cellMon S J) (MRingOver S ι ⧸ V)) :
    KH.cellRes S (MRingOver S ι ⧸ V) J I (s • x) = s • KH.cellRes S (MRingOver S ι ⧸ V) J I x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«cellRes_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cellRes_smul_fb9141a330bb
