-- Prove2me | Theorems.hex_99.hex_ca.Thm_P2M_Formalism_MainNotions_GL3Theta_lamC_mem__e980fd872bda
-- name    : P2M_Formalism_MainNotions_GL3Theta_lamC_mem__e980fd872bda
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:35:08.183844+00:00
-- url     : https://prove2.me/theorems/99caf315-e3b5-50f7-957e-0cce4ea55c8e
-- title:
--   P2 M Formalism Main Notions GL3 Theta lam C mem  e980fd872bda: P2 M Formalism Main Notions GL3 Theta lam C mem  e980fd872bda
-- statement:
--   The P2 M Formalism Main Notions GL3 Theta lam C mem  e980fd872bda construction uses the P2 M Formalism Main Notions GL3 Theta lam C mem  e980fd872bda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/FamilyLogGammaSmallHolds.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/FamilyLogGammaSmallHolds.lean#L23-L25

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LocBasisPlace
import Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_5d.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormOnePowerPrincipal_PowPrincipal
import Mathlib
import Definitions.hex_41.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemilocalBasis_IsPID
import Definitions.hex_b7.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalBasisAtPrime_Imports
import Definitions.hex_00.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyLogGammaSmallHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric NumberField

theorem P2M_Formalism_MainNotions_GL3Theta_lamC_mem__e980fd872bda {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {x : ℂ} (h : x ∈ Qbar) :
    lamC lam x = lam ⟨x, h⟩ := by sorry

alias «Formalism».«MainNotions».«GL3Theta».«lamC_mem'» := P2M_Formalism_MainNotions_GL3Theta_lamC_mem__e980fd872bda
