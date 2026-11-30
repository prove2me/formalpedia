-- Prove2me | Theorems.hex_6d.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_homotopy_3c116dca11b9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_homotopy_3c116dca11b9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:11.514148+00:00
-- url     : https://prove2.me/theorems/6d11139e-8beb-5c5e-ae0d-3079c7c52ed8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact coeffs homotopy 3c116dca11b9: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact coeffs homotopy 3c116dca11b9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact coeffs homotopy 3c116dca11b9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact coeffs homotopy 3c116dca11b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L158-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L158-L179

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_homotopy_3c116dca11b9 {n : ℕ}
    (v : ∀ I : KH.Cell K ι n, Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V))
    {p : ℕ} (φ : KosC S ι V R p n) (I : KH.Cell K ι n) :
    coeffs (homotopy v p φ) I = wedge (v I) (coeffs φ I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«coeffs_homotopy» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_homotopy_3c116dca11b9
