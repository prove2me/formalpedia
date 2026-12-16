-- Prove2me | Theorems.hex_b7.hex_25.Thm_GlobalTheory_SympQ_wpQ_nondeg
-- name    : GlobalTheory.SympQ.wpQ_nondeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:24:13.345926+00:00
-- url     : https://prove2.me/theorems/b7258fed-74ec-57d6-bce9-cd2280722459
-- title:
--   Symp Q: wp Q nondeg
-- statement:
--   The Symp Q construction uses the wp Q nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprModTrivialQuotientPairingNondegenerate.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprModTrivialQuotientPairingNondegenerate.lean#L37-L60

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WpQTrivRight
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegra
import Definitions.hex_9b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLaws
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_f0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprModTrivialQuotientPairingNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.SympQ

theorem GlobalTheory.SympQ.wpQ_nondeg : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (D : DegData R (maximalIdeal R)) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (N : GlobalTheory.Ex.NumD F) (ν : GlobalTheory.Ex.NumOf D.toPre F N) (n : ℕ), 0 < n → ∀ x : GlobalTheory.SympQ.Qq N n, (∀ y, GlobalTheory.SympQ.wpQ N n x y = 1) → x = 1 := by sorry
