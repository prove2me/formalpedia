-- Prove2me | Theorems.hex_9e.hex_69.Thm_GlobalTheory_ProlongConj_smul_valuation_lt_one_iff
-- name    : GlobalTheory.ProlongConj.smul_valuation_lt_one_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:43:23.974158+00:00
-- url     : https://prove2.me/theorems/9e694afc-15e6-5d74-b650-8d025d86d33c
-- title:
--   Prolong Conj: smul valuation lt one iff
-- statement:
--   The Prolong Conj construction uses the smul valuation lt one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTransitiveOnValuationRings.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTransitiveOnValuationRings.lean#L80-L86

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemValuationSubringOfIsIntegral
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraBis
import Definitions.hex_3c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnValuationRings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ProlongConj

theorem GlobalTheory.ProlongConj.smul_valuation_lt_one_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (g : Ω ≃ₐ[K] Ω)
    (A : ValuationSubring Ω) (y : Ω) :
    (g • A).valuation y < 1 ↔ A.valuation ((g⁻¹ : Ω ≃ₐ[K] Ω) y) < 1 := by sorry
