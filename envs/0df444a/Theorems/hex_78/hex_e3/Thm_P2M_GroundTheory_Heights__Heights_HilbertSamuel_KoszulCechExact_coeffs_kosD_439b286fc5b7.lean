-- Prove2me | Theorems.hex_78.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_kosD_439b286fc5b7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_kosD_439b286fc5b7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:58.014842+00:00
-- url     : https://prove2.me/theorems/78e36cd6-cbe1-5d55-b214-7d11c1e3e167
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact coeffs kos D 439b286fc5b7: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact coeffs kos D 439b286fc5b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact coeffs kos D 439b286fc5b7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact coeffs kos D 439b286fc5b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L137-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L137-L156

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_kosD_439b286fc5b7 (z : Fin R → KH.CechC S ι (MRingOver S ι ⧸ V) 0) {p n : ℕ} (φ : KosC S ι V R (p + 1) n)
    (I : KH.Cell K ι n) : coeffs (kosD z p n φ) I = contr (fun j => restrict0 (z j) I) (coeffs φ I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«coeffs_kosD» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_kosD_439b286fc5b7
