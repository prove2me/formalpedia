-- Prove2me | Theorems.hex_8e.hex_d5.Thm_UpperTheory_traces_from_eigenvalues_rank2
-- name    : UpperTheory.traces_from_eigenvalues_rank2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:15:19.713401+00:00
-- url     : https://prove2.me/theorems/8ed59be1-bcdf-5de4-bf06-e9b09c9b43de
-- title:
--   Upper Theory: traces from eigenvalues rank2
-- statement:
--   The Upper Theory construction uses the traces from eigenvalues rank2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/TracesFromEigenvaluesRank2.lean#L4-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/TracesFromEigenvaluesRank2.lean#L4-L45

import Definitions.hex_f0.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Classifies
import Definitions.hex_84.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TracesFromEigenvaluesRank2
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d0.hex_6c.Thm_UpperTheory_V_Af_TrData_Classifies_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af

theorem UpperTheory.traces_from_eigenvalues_rank2 :
    ∀ (p h e : ℕ), ∀ D : EigData 2 p ![(e : ℤ), -(e : ℤ)] 0, ∃ (T : TrData (p ^ h) e) (u : D.S ≃ T.S), ∀ s, T.t (u s) = 1 + ((D.β s).map fun b => b⁻¹ ^ h).sum := by sorry
