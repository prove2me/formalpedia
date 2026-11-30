-- Prove2me | Theorems.hex_b9.hex_1f.Thm_GlobalTheory_NRows_ine_conj_of_smul
-- name    : GlobalTheory.NRows.ine_conj_of_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:57:30.527131+00:00
-- url     : https://prove2.me/theorems/b91f04bb-eb31-5943-9702-7618c28af27f
-- title:
--   NRows: ine conj of smul
-- statement:
--   The NRows construction uses the ine conj of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeGaloisLocalWeights.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeGaloisLocalWeights.lean#L11-L31

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.NRows
open Pointwise

theorem GlobalTheory.NRows.ine_conj_of_smul {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {A : ValuationSubring Ω} {g σ : G F Ω} (hσ : σ ∈ Ine (F := F) (g • A)) :
    g⁻¹ * σ * g ∈ Ine (F := F) A := by sorry
