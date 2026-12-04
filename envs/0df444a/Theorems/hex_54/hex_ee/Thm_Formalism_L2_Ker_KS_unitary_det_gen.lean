-- Prove2me | Theorems.hex_54.hex_ee.Thm_Formalism_L2_Ker_KS_unitary_det_gen
-- name    : Formalism.L2.Ker.KS.unitary_det_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:26:31.128397+00:00
-- url     : https://prove2.me/theorems/54ee321c-c79b-563c-b53d-b6d36ac9786d
-- title:
--   KS: unitary det gen
-- statement:
--   The KS construction uses the unitary det gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapNon.lean#L263-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapNon.lean#L263-L298

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_c8.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapNon
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.L2.Th1.H (stdLat imgLat relIdx IsIsom)

theorem Formalism.L2.Ker.KS.unitary_det_gen (L : PeriodPair) {m : Type} [Fintype m] [DecidableEq m] (u : (m → ℂ) ≃ₗ[ℂ] (m → ℂ))
    (hiso : IsIsom (Formalism.L2.Th1.H.stdH L m) (Formalism.L2.Th1.H.stdH L m) (u : (m → ℂ) →ₗ[ℂ] (m → ℂ))) :
    LinearMap.det (u : (m → ℂ) →ₗ[ℂ] (m → ℂ)) * conj (LinearMap.det (u : (m → ℂ) →ₗ[ℂ] (m → ℂ))) = 1 := by sorry
