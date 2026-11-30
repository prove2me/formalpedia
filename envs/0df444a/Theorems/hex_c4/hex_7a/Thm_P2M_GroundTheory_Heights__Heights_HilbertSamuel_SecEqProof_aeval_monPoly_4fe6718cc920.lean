-- Prove2me | Theorems.hex_c4.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_aeval_monPoly_4fe6718cc920
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_aeval_monPoly_4fe6718cc920
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:24:54.42816+00:00
-- url     : https://prove2.me/theorems/c47a2ec0-6e0d-54f5-b9be-c6fbc467aa84
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof aeval mon Poly 4fe6718cc920: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof aeval mon Poly 4fe6718cc920
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof aeval mon Poly 4fe6718cc920 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof aeval mon Poly 4fe6718cc920 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L38-L40

import Mathlib
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_aeval_monPoly_4fe6718cc920 (y : (Σ k, ι k) → Ω) (μ : (Σ k, ι k) → ℕ) : aeval y (monPoly μ) = monVal y μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecEqProof».«aeval_monPoly» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_aeval_monPoly_4fe6718cc920
