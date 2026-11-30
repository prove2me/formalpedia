-- Prove2me | Theorems.hex_4d.hex_40.Thm_GlobalTheory_InertialTypes_not_mem_placesOver_of_ne
-- name    : GlobalTheory.InertialTypes.not_mem_placesOver_of_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:10:04.85816+00:00
-- url     : https://prove2.me/theorems/4d40cf58-9778-53e4-b4c1-844d9a03d75d
-- title:
--   Inertial Types: not mem places Over of ne
-- statement:
--   The Inertial Types construction uses the not mem places Over of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotMemPlacesOverOfNeAlt.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotMemPlacesOverOfNeAlt.lean#L13-L20

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentification
import Definitions.hex_4e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParameterMonodromyZeroOfUnramified
import Definitions.hex_5a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharPolLpCharOfUnr
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.InertialTypes

theorem GlobalTheory.InertialTypes.not_mem_placesOver_of_ne {E : Type} [Field E] [NumberField E] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ placesOver E p) : w ∉ placesOver E q := by sorry
