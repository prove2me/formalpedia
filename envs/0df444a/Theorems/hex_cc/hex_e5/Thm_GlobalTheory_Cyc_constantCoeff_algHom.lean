-- Prove2me | Theorems.hex_cc.hex_e5.Thm_GlobalTheory_Cyc_constantCoeff_algHom
-- name    : GlobalTheory.Cyc.constantCoeff_algHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:42:15.650405+00:00
-- url     : https://prove2.me/theorems/cce5c061-aaf0-56cc-9337-47d9102909af
-- title:
--   Cyc: constant Coeff alg Hom
-- statement:
--   The Cyc construction uses the constant Coeff alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfConstantCoeffZero.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgHomExtOfConstantCoeffZero.lean#L32-L42

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc

theorem GlobalTheory.Cyc.constantCoeff_algHom {O : Type} [CommRing O]
    (f : PowerSeries O →ₐ[O] PowerSeries O)
    (h0 : PowerSeries.constantCoeff (f PowerSeries.X) = 0) (a : PowerSeries O) :
    PowerSeries.constantCoeff (f a) = PowerSeries.constantCoeff a := by sorry
