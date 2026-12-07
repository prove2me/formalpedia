-- Prove2me | Theorems.hex_c6.hex_ac.Thm_GlobalTheory_ThK_FiniteLevelDerivatives_zfin_add
-- name    : GlobalTheory.ThK.FiniteLevelDerivatives.zfin_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:16.691568+00:00
-- url     : https://prove2.me/theorems/c6acd362-849d-59ab-9da8-4794a3cdbcc2
-- title:
--   Finite Level Derivatives: zfin add
-- statement:
--   The Finite Level Derivatives construction uses the zfin add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZfinOfThetaSub.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZfinOfThetaSub.lean#L39-L47

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineCorrespondsToLineStatement
import Definitions.hex_a3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivativeStatement
import Definitions.hex_8b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineFactorAsProductLinesStatement
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProductOfRealLinesStatement
import Definitions.hex_2b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZfinOfThetaSub
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FiniteLevelDerivatives
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.ThK.FiniteLevelDerivatives.zfin_add {f h : GAd σ J → ℂ} (hf : IsSm σ J f) (hh : IsSm σ J h)
    (h1 : FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ z, IsCentral σ J z ∧ u = dop z f}))
    (h2 : FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ z, IsCentral σ J z ∧ u = dop z h})) :
    FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ z, IsCentral σ J z ∧ u = dop z (f + h)}) := by sorry
