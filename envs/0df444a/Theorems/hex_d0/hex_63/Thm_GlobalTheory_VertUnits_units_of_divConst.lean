-- Prove2me | Theorems.hex_d0.hex_63.Thm_GlobalTheory_VertUnits_units_of_divConst
-- name    : GlobalTheory.VertUnits.units_of_divConst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:35:28.488295+00:00
-- url     : https://prove2.me/theorems/d063a7eb-9c6a-50c4-bc74-b9ad8c579a1c
-- title:
--   Vert Units: units of div Const
-- statement:
--   The Vert Units construction uses the units of div Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsLocalizationStrictHenselianEqConstMulUnit.lean#L15-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsLocalizationStrictHenselianEqConstMulUnit.lean#L15-L55

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_a8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsClosedPointsOfOriginStatement
import Definitions.hex_dc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsGenericFibreOfClosedPointsStatement
import Definitions.hex_c1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsAllPrimesOfClosedFibreStatement
import Definitions.hex_11.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstOriginStatement
import Definitions.hex_73.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationStrictHenselianEqConstMulUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnits

theorem GlobalTheory.VertUnits.units_of_divConst (T O : Type) [CommRing T] [IsDomain T] [CommRing O] [Algebra T O]
    (h : DivConst T O)
    (u : (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T)))ˣ) :
    ∃ (c d : T) (w : Oˣ), c ≠ 0 ∧ d ≠ 0 ∧
      (u : Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T))) *
          algebraMap O (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T)))
            (algebraMap T O d) =
        algebraMap O (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T)))
            (algebraMap T O c) *
          algebraMap O (Localization (Algebra.algebraMapSubmonoid O (nonZeroDivisors T))) (w : O) := by sorry
