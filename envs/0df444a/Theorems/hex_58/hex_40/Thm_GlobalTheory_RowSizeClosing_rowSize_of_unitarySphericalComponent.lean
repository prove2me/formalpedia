-- Prove2me | Theorems.hex_58.hex_40.Thm_GlobalTheory_RowSizeClosing_rowSize_of_unitarySphericalComponent
-- name    : GlobalTheory.RowSizeClosing.rowSize_of_unitarySphericalComponent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:23.351131+00:00
-- url     : https://prove2.me/theorems/584017d9-843b-5087-863a-2bd76635f99e
-- title:
--   Row Size Closing: row Size of unitary Spherical Component
-- statement:
--   The Row Size Closing construction uses the row Size of unitary Spherical Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowSizeOfUnitarySphericalComponent.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowSizeOfUnitarySphericalComponent.lean#L9-L11

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowSizeOfUnitarySphericalComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowSizeClosing

theorem GlobalTheory.RowSizeClosing.rowSize_of_unitarySphericalComponent :
    ∀ (D : D7), GlobalTheory.RowSatakeBound.UnitarySphericalComponent D.nd D.naut → GlobalTheory.RowCopy.RowSize D := by sorry
