-- Prove2me | Theorems.hex_66.hex_37.Thm_GlobalTheory_CompFun_isField_tensor
-- name    : GlobalTheory.CompFun.isField_tensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:54:38.739783+00:00
-- url     : https://prove2.me/theorems/6637dad6-3e75-555c-afa1-aae9e1379b07
-- title:
--   Comp Fun: is Field tensor
-- statement:
--   The Comp Fun construction uses the is Field tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsWeightZeroSectionOfPeriodSpaceFunction.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsWeightZeroSectionOfPeriodSpaceFunction.lean#L17-L40

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsWeightZeroSectionOfPeriodSpaceFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompFun
open GlobalTheory.CompIdem

theorem GlobalTheory.CompFun.isField_tensor {K κ F : Type} [Field K] [CharZero K] [Field κ] [Field F] [Algebra K κ] [Algebra K F]
    [FiniteDimensional K F] (h : ∀ x : κ, IsIntegral K x → x ∈ (algebraMap K κ).range) : IsField (κ ⊗[K] F) := by sorry
