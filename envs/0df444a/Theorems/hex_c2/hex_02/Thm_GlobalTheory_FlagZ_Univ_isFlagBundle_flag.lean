-- Prove2me | Theorems.hex_c2.hex_02.Thm_GlobalTheory_FlagZ_Univ_isFlagBundle_flag
-- name    : GlobalTheory.FlagZ.Univ.isFlagBundle_flag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:53:40.364071+00:00
-- url     : https://prove2.me/theorems/c2024df8-fc35-5635-927b-4f7132846382
-- title:
--   Univ: is Flag Bundle flag
-- statement:
--   The Univ construction uses the is Flag Bundle flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsFlagBundleIsArithVar.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsFlagBundleIsArithVar.lean#L32-L36

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_9c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalSubbundleRankStatement
import Definitions.hex_7c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoInclLastStatement
import Definitions.hex_45.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftUniqueStatement
import Definitions.hex_1f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyLiftExistsStatement
import Definitions.hex_5f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFlagBundleIsArithVar
import Theorems.hex_ab.hex_e8.Thm_GlobalTheory_Published_GoodChernWeil_flag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open GlobalTheory.QCoh (freeModule)
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
variable (ι : Type) [Fintype ι] (N : ℕ)

theorem GlobalTheory.FlagZ.Univ.isFlagBundle_flag :
    IsFlagBundle (flStr ι N) (fun _ : ι => freeModule (Sp ℤ) (Fin N)) (fun _ => N) (flag ι N) := by sorry
