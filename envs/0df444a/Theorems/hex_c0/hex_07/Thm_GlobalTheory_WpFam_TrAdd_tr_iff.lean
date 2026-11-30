-- Prove2me | Theorems.hex_c0.hex_07.Thm_GlobalTheory_WpFam_TrAdd_tr_iff
-- name    : GlobalTheory.WpFam.TrAdd.tr_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:23:45.458441+00:00
-- url     : https://prove2.me/theorems/c0072c48-a07f-5d07-bbcd-1b394f3257ba
-- title:
--   Tr Add: tr iff
-- statement:
--   The Tr Add construction uses the tr iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIdeleTranslateIntegralAdditiveTotalProperties.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIdeleTranslateIntegralAdditiveTotalProperties.lean#L18-L21

import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_6b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdeleTranslateIntegralAdditiveTotalProperties
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)
noncomputable section
open GlobalTheory GlobalTheory.WpFam GlobalTheory.WpFam.TrAdd
open IsDedekindDomain GlobalTheory.Idele
open scoped nonZeroDivisors

theorem GlobalTheory.WpFam.TrAdd.tr_iff {K : Type} [Field K] [NumberField K] (t : (Af K)ˣ) (x x' : K) :
    Tr t x x' ↔ (t : Af K) * algebraMap K (Af K) x' - algebraMap K (Af K) x ∈
      adelicIdeal (1 : FractionalIdeal (𝓞 K)⁰ K) := by sorry
