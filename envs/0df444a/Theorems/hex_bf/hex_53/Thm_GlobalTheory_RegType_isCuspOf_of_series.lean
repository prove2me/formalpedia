-- Prove2me | Theorems.hex_bf.hex_53.Thm_GlobalTheory_RegType_isCuspOf_of_series
-- name    : GlobalTheory.RegType.isCuspOf_of_series
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:47:49.766504+00:00
-- url     : https://prove2.me/theorems/bf538eaa-0074-5095-9806-2b7405f6c1f2
-- title:
--   Reg Type: is Cusp Of of series
-- statement:
--   The Reg Type construction uses the is Cusp Of of series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfIsSubquotient.lean#L165-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfIsSubquotient.lean#L165-L176

import Mathlib
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_04.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentMulOfMapsToParabolicInduction
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_d4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroSupercuspidalCuspidalModule
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationUnitsMapEqOne
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_ad.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfIsSubquotient
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegType
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.RegType.isCuspOf_of_series (L : LabelDatum g) (h5 : 5 ≤ g) (hA : AllLab L) {d : ℕ} (τ : FDRep ℂ (Gn g d))
    (hc : IsCusp τ.character) (f : (ZMod g)[X])
    (he : Representation.asAlgebraHom τ.ρ ((sysOf L h5 hA).e d f) = 1) : IsCuspOf L f τ.character := by sorry
