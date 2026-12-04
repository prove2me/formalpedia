-- Prove2me | Theorems.hex_5b.hex_5c.Thm_GlobalTheory_localRing_finite_ideals_of_maximalIdeal_principal_nilpotent
-- name    : GlobalTheory.localRing_finite_ideals_of_maximalIdeal_principal_nilpotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:56.201405+00:00
-- url     : https://prove2.me/theorems/5b5c0411-1933-5164-9818-132be215cf9d
-- title:
--   Global Theory: local Ring finite ideals of maximal Ideal principal nilpotent
-- statement:
--   The Global Theory construction uses the local Ring finite ideals of maximal Ideal principal nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingFiniteIdealsOfMaximalIdealPrincipalNilp.lean#L16-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingFiniteIdealsOfMaximalIdealPrincipalNilp.lean#L16-L62

import Mathlib
import Definitions.hex_13.hex_12.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainFibFinite
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_99.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingFiniteIdealsOfMaximalIdealPrincipalNilp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IwLevel
open GlobalTheory

theorem GlobalTheory.localRing_finite_ideals_of_maximalIdeal_principal_nilpotent :
    ∀ (S : Type) [CommRing S] [IsLocalRing S], (IsLocalRing.maximalIdeal S).IsPrincipal →
    IsNilpotent (IsLocalRing.maximalIdeal S) → (Set.univ : Set (Ideal S)).Finite := by sorry
