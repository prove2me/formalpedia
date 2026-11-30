-- Prove2me | Theorems.hex_76.hex_d6.Thm_P2M_Formalism_MainNotions_BridgeLemma_cond_gen__c88b7fd51c3d
-- name    : P2M_Formalism_MainNotions_BridgeLemma_cond_gen__c88b7fd51c3d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:05.275265+00:00
-- url     : https://prove2.me/theorems/76d6a10a-7376-508a-9dc1-33fc073063f6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma cond gen  c88b7fd51c3d: P2 M Formalism Main Notions Bridge Lemma cond gen  c88b7fd51c3d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma cond gen  c88b7fd51c3d construction uses the P2 M Formalism Main Notions Bridge Lemma cond gen  c88b7fd51c3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L519-L527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L519-L527

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)

theorem P2M_Formalism_MainNotions_BridgeLemma_cond_gen__c88b7fd51c3d (c : F) (ν gp ot : ℕ) (hg : ((gp : ℕ) : A.Fp) ≠ 0) (ho : ((ot : ℕ) : A.Fp) ≠ 0)
    (hvo : valuation A.Fp ((ot : ℕ) : A.Fp) = 1) (k : ℕ) (y : E) :
    A.ιE (y * algebraMap F E ((((gp * ot : ℕ)) : F) ^ k * c ^ ν)) ∈ A.O ↔
      algebraMap A.Fp A.Ep (((gp : ℕ) : A.Fp) ^ k) * (algebraMap A.Fp A.Ep ((A.ιF c) ^ ν) * A.ιE y) ∈ A.O := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«cond_gen'» := P2M_Formalism_MainNotions_BridgeLemma_cond_gen__c88b7fd51c3d
