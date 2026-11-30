-- Prove2me | Theorems.hex_d4.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocIdealKer_proof_33fbe0b73b36
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocIdealKer_proof_33fbe0b73b36
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:00:58.907132+00:00
-- url     : https://prove2.me/theorems/d470d4bc-936f-5248-8b7d-2c2ebbfa180d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Loc Ideal Ker proof 33fbe0b73b36: P2 M Ground Theory Heights  Heights Hilbert Samuel Loc Ideal Ker proof 33fbe0b73b36
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Loc Ideal Ker proof 33fbe0b73b36 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Loc Ideal Ker proof 33fbe0b73b36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocIdealKer.lean#L101-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocIdealKer.lean#L101-L166

import Mathlib
import Definitions.hex_3f.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocIdealKer
import Definitions.hex_92.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocIdealKer
import Theorems.hex_b4.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_proof_3e1de966b9e3
import Theorems.hex_97.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_proof_5074117096db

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.LocIdealKer
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {𝓜 : (K → ℤ) → Submodule S M}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocIdealKer_proof_33fbe0b73b36 : LocIdealKer.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LocIdealKer».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocIdealKer_proof_33fbe0b73b36
