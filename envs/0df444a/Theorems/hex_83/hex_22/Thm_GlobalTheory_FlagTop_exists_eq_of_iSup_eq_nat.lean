-- Prove2me | Theorems.hex_83.hex_22.Thm_GlobalTheory_FlagTop_exists_eq_of_iSup_eq_nat
-- name    : GlobalTheory.FlagTop.exists_eq_of_iSup_eq_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:41:42.587944+00:00
-- url     : https://prove2.me/theorems/8322fe98-38af-570c-9bec-017304f2db4e
-- title:
--   Flag Top: exists eq of i Sup eq nat
-- statement:
--   The Flag Top construction uses the exists eq of i Sup eq nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietyArithDimension.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietyArithDimension.lean#L25-L41

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundleStatement
import Definitions.hex_b2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleTotalSpaceIrreducibleStatement
import Definitions.hex_a1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectiveOverBaseStatement
import Definitions.hex_0a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimensionStatement
import Definitions.hex_16.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectionSurjective
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundlePullFlag
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagTop
open TopologicalSpace Limits

theorem GlobalTheory.FlagTop.exists_eq_of_iSup_eq_nat {ι : Type} (f : ι → WithBot ℕ∞) (n : ℕ) (h : ⨆ i, f i = n) : ∃ i, f i = n := by sorry
