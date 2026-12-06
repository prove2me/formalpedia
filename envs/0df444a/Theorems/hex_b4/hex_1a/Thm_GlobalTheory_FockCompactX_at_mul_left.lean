-- Prove2me | Theorems.hex_b4.hex_1a.Thm_GlobalTheory_FockCompactX_at_mul_left
-- name    : GlobalTheory.FockCompactX.at_mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:01:17.328553+00:00
-- url     : https://prove2.me/theorems/b41a75cb-db6f-5110-9ca9-58452773b237
-- title:
--   Fock Compact X: at mul left
-- statement:
--   The Fock Compact X construction uses the at mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstMemberMaximalCompactPreservesPolynomialFock.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstMemberMaximalCompactPreservesPolynomialFock.lean#L19-L21

import Mathlib
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_7c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberMaximalCompactPreservesPolynomialFock
import Theorems.hex_59.hex_f2.Thm_GlobalTheory_VacAny_at_mul_left
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.FockCompactX
open GlobalTheory.RealLift GlobalTheory.FockCompactW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.FockCompactX.at_mul_left {m p q : Type} [Fintype p] {z : Matrix p q (AE F E)} (hz : At (evI F) z)
    (A : Matrix m p (AE F E)) : At (evI F) (A * z) := by sorry
