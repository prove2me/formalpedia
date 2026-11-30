-- Prove2me | Theorems.hex_7e.hex_ef.Thm_Formalism_MainNotions_BridgeLemma_scal_iff
-- name    : Formalism.MainNotions.BridgeLemma.scal_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:08:56.121109+00:00
-- url     : https://prove2.me/theorems/7eef5ad0-9d09-4fc3-9715-e48e1b7123df
-- title:
--   Bridge Lemma: scal iff
-- statement:
--   The Bridge Lemma construction uses the scal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L194-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L194-L205

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)

theorem Formalism.MainNotions.BridgeLemma.scal_iff (S : Set A.Ep) (hS : ∀ b ∈ 𝒪[A.Fp], ∀ z ∈ S, algebraMap A.Fp A.Ep b * z ∈ S) (b b' : A.Fp) (hb : b ≠ 0)
    (hb' : b' ≠ 0) (hv : valuation A.Fp b = valuation A.Fp b') (z : A.Ep) :
    algebraMap A.Fp A.Ep b * z ∈ S ↔ algebraMap A.Fp A.Ep b' * z ∈ S := by sorry
