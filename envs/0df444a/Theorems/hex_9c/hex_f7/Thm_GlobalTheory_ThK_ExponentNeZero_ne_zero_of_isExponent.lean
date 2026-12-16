-- Prove2me | Theorems.hex_9c.hex_f7.Thm_GlobalTheory_ThK_ExponentNeZero_ne_zero_of_isExponent
-- name    : GlobalTheory.ThK.ExponentNeZero.ne_zero_of_isExponent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:42:00.617579+00:00
-- url     : https://prove2.me/theorems/9cf76799-d849-50cd-8920-2a686df78d64
-- title:
--   Exponent Ne Zero: ne zero of is Exponent
-- statement:
--   The Exponent Ne Zero construction uses the ne zero of is Exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameDualSoType.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameDualSoType.lean#L21-L28

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRationalFrameExpansionStatement
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubquotientPrincipalSeriesStatement
import Definitions.hex_e5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesIrreducibleStatement
import Definitions.hex_9c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDualSoType
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open IsDedekindDomain
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ExponentNeZero

theorem GlobalTheory.ThK.ExponentNeZero.ne_zero_of_isExponent {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
    {S : Finset (Fin r)} {φ : GAd σ J → ℂ} {s : Fin r → ℂ} (h : GlobalTheory.StdPar.IsExponent σ J X Y S φ s) : φ ≠ 0 := by sorry
