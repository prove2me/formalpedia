-- Prove2me | Theorems.hex_56.hex_b9.Thm_GlobalTheory_KerSubInf_actsD_zero
-- name    : GlobalTheory.KerSubInf.actsD_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:23:27.018595+00:00
-- url     : https://prove2.me/theorems/56b97653-2a62-5b46-9240-e036c046e28c
-- title:
--   Ker Sub Inf: acts D zero
-- statement:
--   The Ker Sub Inf construction uses the acts D zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaIdentity.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaIdentity.lean#L13-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_73.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
open GlobalTheory GlobalTheory.KerSubInf

theorem GlobalTheory.KerSubInf.actsD_zero {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (T : ℝ → Module.End ℂ ((κ → AF F) → ℂ)) :
    ActsD (evI F) (fun t => ⇑(T t)) ⇑(0 : SInf F κ) ⇑(0 : SInf F κ) := by sorry
