-- Prove2me | Theorems.hex_97.hex_03.Thm_GlobalTheory_ThetaGLCover_exists_generator
-- name    : GlobalTheory.ThetaGLCover.exists_generator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:11:52.946421+00:00
-- url     : https://prove2.me/theorems/9703c5d6-7a90-57eb-9c85-789abe8279d2
-- title:
--   Theta GLCover: exists generator
-- statement:
--   The Theta GLCover construction uses the exists generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteLengthLeviQuotient.lean#L172-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteLengthLeviQuotient.lean#L172-L221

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
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_SelfDualGenus_exists_generator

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
omit hc ho
include h1 hm hl

theorem GlobalTheory.ThetaGLCover.exists_generator [IsTopologicalGroup H] [SigmaCompactSpace H] [LocallyCompactSpace Y]
    (hcc : Continuous fun p : Y × H => r p.1 p.2) (htr : ∀ y y', ∃ h, r y h = y')
    (hb : ∀ U ∈ 𝓝 (1 : H), ∃ K : Subgroup H, IsOpen (K : Set H) ∧ IsCompact (K : Set H) ∧ (K : Set H) ⊆ U)
    (hcs : IsSmoothChar c) : ∃ v : M, ∀ Φ, l Φ ∈ Submodule.span ℂ {v} := by sorry
