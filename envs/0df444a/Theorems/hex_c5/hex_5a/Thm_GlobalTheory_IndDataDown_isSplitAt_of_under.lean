-- Prove2me | Theorems.hex_c5.hex_5a.Thm_GlobalTheory_IndDataDown_isSplitAt_of_under
-- name    : GlobalTheory.IndDataDown.isSplitAt_of_under
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:34:52.596296+00:00
-- url     : https://prove2.me/theorems/c55a8471-d894-57b3-b863-70e4140cc6d4
-- title:
--   Ind Data Down: is Split At of under
-- statement:
--   The Ind Data Down construction uses the is Split At of under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexConjAlgebraMap.lean#L53-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexConjAlgebraMap.lean#L53-L81

import Mathlib
import Definitions.hex_f1.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsOrbitProd
import Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormVLeOfFix
import Definitions.hex_a1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianTotallyRealExtPrescribedCompletionStatement
import Definitions.hex_df.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCmFieldLiftDisjointOfRealSolvableStatement
import Definitions.hex_6c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexConjAlgebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.CuspRep GlobalTheory.FunExt
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.IndDataDown

theorem GlobalTheory.IndDataDown.isSplitAt_of_under (K K' : Type) [Field K] [NumberField K] [IsCMField K] [Field K'] [NumberField K']
    [IsCMField K'] [Algebra K K'] (x : HeightOneSpectrum (𝓞 K)) (x' : HeightOneSpectrum (𝓞 K')) :
    x'.under (𝓞 K) = x → GlobalTheory.UnitaryBC.IsSplitAt x → GlobalTheory.UnitaryBC.IsSplitAt x' := by sorry
