-- Prove2me | Theorems.hex_88.hex_c1.Thm_GlobalTheory_ThetaGLCover_map_orbInd_normal
-- name    : GlobalTheory.ThetaGLCover.map_orbInd_normal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:11:21.45127+00:00
-- url     : https://prove2.me/theorems/88c12e6c-544f-52d6-a6b6-430f91d1dfbf
-- title:
--   Theta GLCover: map orb Ind normal
-- statement:
--   The Theta GLCover construction uses the map orb Ind normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteLengthLeviQuotient.lean#L112-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteLengthLeviQuotient.lean#L112-L143

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_34.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingTopEmb
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatSweepSmoothlyInduced
import Definitions.hex_e4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankFiltrationExists
import Definitions.hex_fc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmIndCoinvariants
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_28.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfFiniteDimensional
import Definitions.hex_31.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotient
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences Matrix Topology
open GlobalTheory GlobalTheory.ThetaGLCover
variable {H Y : Type} [Group H] [TopologicalSpace H] [TopologicalSpace Y] [T2Space Y]
variable {r : Y → H → Y} (hc : ∀ y, Continuous (r y)) (ho : ∀ y, IsOpenMap (r y))
  (h1 : ∀ x, r x 1 = x) (hm : ∀ x g h, r x (g * h) = r (r x g) h)
variable {M : Type} [AddCommGroup M] [Module ℂ M] (c : H →* ℂˣ) (l : SB Y →ₗ[ℂ] M)
  (hl : ∀ h (Φ Φ' : SB Y), (∀ y, Φ'.1 y = (c h : ℂ) * Φ.1 (r y h)) → l Φ' = l Φ)
include h1 hm hl

theorem GlobalTheory.ThetaGLCover.map_orbInd_normal (y : Y) {K J : Subgroup H} (hK1 : IsOpen (K : Set H))
    (hK2 : IsCompact (K : Set H)) (hJ1 : IsOpen (J : Set H)) (hJ2 : IsCompact (J : Set H))
    (hKc : ∀ x ∈ K, c x = 1) (hJK : J ≤ K) (hn : ∀ x ∈ K, ∀ j ∈ J, x * j * x⁻¹ ∈ J) :
    ∃ a : ℂ, a ≠ 0 ∧ l (orbInd r hc ho y hK1 hK2) = a • l (orbInd r hc ho y hJ1 hJ2) := by sorry
