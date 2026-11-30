-- Prove2me | Theorems.hex_98.hex_12.Thm_GlobalTheory_EtC_RedQis_quasiIso_of_cone_acyclic
-- name    : GlobalTheory.EtC.RedQis.quasiIso_of_cone_acyclic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:28:04.258144+00:00
-- url     : https://prove2.me/theorems/98125e0b-a8b7-4b50-864c-01e4b5f71332
-- title:
--   Red Qis: quasi Iso of cone acyclic
-- statement:
--   The Red Qis construction uses the quasi Iso of cone acyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoExtendScalarsZmodOfFlatResolution.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoExtendScalarsZmodOfFlatResolution.lean#L16-L24

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIso
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicExtendScalarsZmodOfFlatBoundedBelowStatement
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFlatEtaleSheafBiprodStatement
import Definitions.hex_26.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFlatEtaleSheafIsoAndZeroStatement
import Definitions.hex_31.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoExtendScalarsZmodOfFlatResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RedQis

theorem GlobalTheory.EtC.RedQis.quasiIso_of_cone_acyclic {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]
    {K L : CochainComplex 𝒜 ℤ} (u : K ⟶ L) (h : (CochainComplex.mappingCone u).Acyclic) : QuasiIso u := by sorry
