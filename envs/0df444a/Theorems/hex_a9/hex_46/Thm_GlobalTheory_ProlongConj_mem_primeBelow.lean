-- Prove2me | Theorems.hex_a9.hex_46.Thm_GlobalTheory_ProlongConj_mem_primeBelow
-- name    : GlobalTheory.ProlongConj.mem_primeBelow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:09.348108+00:00
-- url     : https://prove2.me/theorems/a9467cd6-bec7-532e-9731-f42d42bb1e21
-- title:
--   Prolong Conj: mem prime Below
-- statement:
--   The Prolong Conj construction uses the mem prime Below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTransitiveOnValuationRings.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTransitiveOnValuationRings.lean#L67-L69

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
variable {Ω : Type} [Field Ω]
variable (S : Type) [CommRing S] [IsDomain S] [IsDedekindDomain S] [Algebra S Ω] [IsFractionRing S Ω]

theorem GlobalTheory.ProlongConj.mem_primeBelow {A : ValuationSubring Ω} (hS : ∀ s : S, algebraMap S Ω s ∈ A) (s : S) :
    s ∈ primeBelow S A hS ↔ A.valuation (algebraMap S Ω s) < 1 := by sorry
