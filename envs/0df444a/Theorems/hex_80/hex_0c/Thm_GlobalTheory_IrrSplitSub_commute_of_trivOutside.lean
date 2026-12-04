-- Prove2me | Theorems.hex_80.hex_0c.Thm_GlobalTheory_IrrSplitSub_commute_of_trivOutside
-- name    : GlobalTheory.IrrSplitSub.commute_of_trivOutside
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:54:27.67455+00:00
-- url     : https://prove2.me/theorems/800cc86b-a5b0-5713-8b19-90e39dbfe118
-- title:
--   Irr Split Sub: commute of triv Outside
-- statement:
--   The Irr Split Sub construction uses the commute of triv Outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubspaceTrivialOutsideSplitPlac.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubspaceTrivialOutsideSplitPlac.lean#L15-L30

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubspaceTrivialOutsideSplitPlac
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.IrrSplitSub
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.IrrSplitSub.commute_of_trivOutside (s : SplitPlace L) {x y : GAf L n} (hx : TrivOutside {s.v} x)
    (hy : TrivOutside {s.v}ᶜ y) : x * y = y * x := by sorry
