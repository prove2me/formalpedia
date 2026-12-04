-- Prove2me | Theorems.hex_c2.hex_72.Thm_Formalism_L2_Ker_KS_det_unit_nonsplit
-- name    : Formalism.L2.Ker.KS.det_unit_nonsplit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:18:06.971944+00:00
-- url     : https://prove2.me/theorems/c272ba3b-2631-55da-85d4-236ef74c443a
-- title:
--   KS: det unit nonsplit
-- statement:
--   The KS construction uses the det unit nonsplit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapNon.lean#L236-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapNon.lean#L236-L243

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_c8.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapNon
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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
variable {D : D7}

theorem Formalism.L2.Ker.KS.det_unit_nonsplit (p : ℕ) [Fact p.Prime] (hs : ¬ SplitK D p) (ι : ℂ ≃+* ℂ_[p]) (x : D.host.K)
    (h : D.host.φ₀ (x : D.host.E) * (starRingEnd ℂ) (D.host.φ₀ (x : D.host.E)) = 1) : ‖ι (D.host.φ₀ (x : D.host.E))‖ = 1 := by sorry
