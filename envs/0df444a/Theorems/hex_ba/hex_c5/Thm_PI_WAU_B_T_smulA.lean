-- Prove2me | Theorems.hex_ba.hex_c5.Thm_PI_WAU_B_T_smulA
-- name    : PI.WAU.B.T_smulA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T12:41:31.958344+00:00
-- url     : https://prove2.me/theorems/bac526f0-224e-4531-8769-68d60f03a965
-- title:
--   B: T smul A
-- statement:
--   The B construction uses the T smul A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicUnimodularity/ExistsNatVec.lean#L105-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicUnimodularity/ExistsNatVec.lean#L105-L111

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_fc.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ExistsNatLocal
import Definitions.hex_6d.hex_b3.Def_Lemmata_NatMulIsIntegral_ExistsNatMulIsIntegral
import Definitions.hex_27.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ExistsNatVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WAU PI.WAU.B
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.UG Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {k : ℕ} {m : Fin k → Fin n → E}

theorem PI.WAU.B.T_smulA {b : Af F} (hb : b ∈ intAd F) {w : Fin n → E ⊗[F] Af F}
    (hw : w ∈ Tset (F := F) m) : incA F E b • w ∈ Tset (F := F) m := by sorry
