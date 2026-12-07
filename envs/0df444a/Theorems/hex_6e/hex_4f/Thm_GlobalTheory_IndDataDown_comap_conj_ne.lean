-- Prove2me | Theorems.hex_6e.hex_4f.Thm_GlobalTheory_IndDataDown_comap_conj_ne
-- name    : GlobalTheory.IndDataDown.comap_conj_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:35:18.56632+00:00
-- url     : https://prove2.me/theorems/6e4f1913-e050-5f7e-aa16-d44081db0467
-- title:
--   Ind Data Down: comap conj ne
-- statement:
--   The Ind Data Down construction uses the comap conj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexConjAlgebraMap.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexConjAlgebraMap.lean#L26-L51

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

theorem GlobalTheory.IndDataDown.comap_conj_ne (K : Type) [Field K] [NumberField K] [IsCMField K] (x : HeightOneSpectrum (𝓞 K))
    (hx : GlobalTheory.UnitaryBC.IsSplitAt x) :
    x.asIdeal.comap ((IsCMField.ringOfIntegersComplexConj K : 𝓞 K ≃ₐ[𝓞 (maximalRealSubfield K)] 𝓞 K) :
      𝓞 K →+* 𝓞 K) ≠ x.asIdeal := by sorry
