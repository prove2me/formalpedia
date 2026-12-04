-- Prove2me | Theorems.hex_cd.hex_35.Thm_GlobalTheory_LevGChar_tame_mul
-- name    : GlobalTheory.LevGChar.tame_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:31:31.997054+00:00
-- url     : https://prove2.me/theorems/cd35d3b7-c17e-5b83-b719-c61110ad3121
-- title:
--   Lev GChar: tame mul
-- statement:
--   The Lev GChar construction uses the tame mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelGroupWithCharacterAtTypePlaces.lean#L451-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelGroupWithCharacterAtTypePlaces.lean#L451-L477

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.LevGChar.tame_mul {M : Type} [Group M] (s : SplitPlace L) (P : HeightOneSpectrum (𝓞 L)) (hP : s.w = P) (t : 𝓞 L → M)
    (hm : ∀ u u' : 𝓞 L, u ∉ P.asIdeal → u' ∉ P.asIdeal → t (u * u') = t u * t u')
    (hc : ∀ u u' : 𝓞 L, u ∉ P.asIdeal → u - u' ∈ P.asIdeal → t u = t u')
    {z z' z'' : s.v.adicCompletion (maximalRealSubfield L)} (hz : Valued.v z = 1) (hz' : Valued.v z' = 1)
    (h : Valued.v (z'' - z * z') < 1) :
    t (NX.resRep s P z'') = t (NX.resRep s P z) * t (NX.resRep s P z') := by sorry
