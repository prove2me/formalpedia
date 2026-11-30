-- Prove2me | Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_isMultiHomog_map_898a9ae49169
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_isMultiHomog_map_898a9ae49169
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:45.798141+00:00
-- url     : https://prove2.me/theorems/ad465923-174a-5ba8-8224-e7846c145d92
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives is Multi Homog map 898a9ae49169: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives is Multi Homog map 89
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives is Multi Homog map 898a9ae49169 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Representatives is Multi Homog map 898a9ae49169 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRepresentatives.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRepresentatives.lean#L20-L22

import Mathlib
import Definitions.hex_d5.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreRepresentatives
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreRepresentatives
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_isMultiHomog_map_898a9ae49169 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {f : MRingOver R ι}
    {a : K → ℕ} (hf : IsMultiHomog f a) : IsMultiHomog (map φ f : MRingOver S ι) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreRepresentatives».«isMultiHomog_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRepresentatives_isMultiHomog_map_898a9ae49169
