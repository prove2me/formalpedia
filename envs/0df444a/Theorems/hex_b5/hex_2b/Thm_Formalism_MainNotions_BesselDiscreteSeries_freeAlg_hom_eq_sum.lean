-- Prove2me | Theorems.hex_b5.hex_2b.Thm_Formalism_MainNotions_BesselDiscreteSeries_freeAlg_hom_eq_sum
-- name    : Formalism.MainNotions.BesselDiscreteSeries.freeAlg_hom_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:19:58.229409+00:00
-- url     : https://prove2.me/theorems/b52bb5d8-5ef1-54a4-b4a6-ed17a4f81247
-- title:
--   Bessel Discrete Series: free Alg hom eq sum
-- statement:
--   The Bessel Discrete Series construction uses the free Alg hom eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharAct.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharAct.lean#L13-L24

import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
import Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open ReciprocityTheory.ChartRestriction.DS

theorem Formalism.MainNotions.BesselDiscreteSeries.freeAlg_hom_eq_sum {X A : Type} [Ring A] [Algebra ℂ A] (φ : FreeAlgebra ℂ X →ₐ[ℂ] A)
    (p : FreeAlgebra ℂ X) :
    φ p = Finsupp.sum (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff
      (fun w c => c • (w.toList.map fun x => φ (FreeAlgebra.ι ℂ x)).prod) := by sorry
