-- Prove2me | Theorems.hex_ac.hex_79.Thm_P2M_Formalism_L2_Ker_KS_stdH_apply__9e2291c9de6f
-- name    : P2M_Formalism_L2_Ker_KS_stdH_apply__9e2291c9de6f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:40.934469+00:00
-- url     : https://prove2.me/theorems/ac79c933-bb37-5445-96ac-6f1ba65cc413
-- title:
--   P2 M Formalism L2 Ker KS std H apply  9e2291c9de6f: P2 M Formalism L2 Ker KS std H apply  9e2291c9de6f
-- statement:
--   The P2 M Formalism L2 Ker KS std H apply  9e2291c9de6f construction uses the P2 M Formalism L2 Ker KS std H apply  9e2291c9de6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapNon.lean#L251-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapNon.lean#L251-L253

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

theorem P2M_Formalism_L2_Ker_KS_stdH_apply__9e2291c9de6f {m : Type} [Fintype m] [DecidableEq m] (L : PeriodPair) (x y : m → ℂ) :
    Formalism.L2.Th1.H.stdH L m x y = ∑ i, x i * ((Formalism.L2.Th1.F.area L : ℝ) : ℂ)⁻¹ * conj (y i) := by sorry

alias «Formalism».«L2».«Ker».«KS».«stdH_apply'» := P2M_Formalism_L2_Ker_KS_stdH_apply__9e2291c9de6f
