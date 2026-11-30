-- Prove2me | Theorems.hex_d9.hex_51.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_homotopy_mem_8ea2097bcf79
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_homotopy_mem_8ea2097bcf79
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:11.337397+00:00
-- url     : https://prove2.me/theorems/d9511df7-521d-5ca5-a4d4-af5536efab8c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact homotopy mem 8ea2097bcf79: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact homotopy mem 8ea2097bcf79
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact homotopy mem 8ea2097bcf79 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact homotopy mem 8ea2097bcf79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L235-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L235-L258

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {R : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_homotopy_mem_8ea2097bcf79 {α c : K → ℤ} {n : ℕ}
    (v : ∀ I : KH.Cell K ι n, Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V))
    (hv : ∀ I j, v I j ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S I.1) (-α))
    {p : ℕ} (φ : KosC S ι V R p n) (hφ : φ ∈ kosPart S ι V R α c p n) :
    homotopy v p φ ∈ kosPart S ι V R α c (p + 1) n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«homotopy_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_homotopy_mem_8ea2097bcf79
