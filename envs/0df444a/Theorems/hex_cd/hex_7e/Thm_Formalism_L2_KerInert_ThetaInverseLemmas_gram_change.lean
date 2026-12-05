-- Prove2me | Theorems.hex_cd.hex_7e.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_gram_change
-- name    : Formalism.L2.KerInert.ThetaInverseLemmas.gram_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:22.111827+00:00
-- url     : https://prove2.me/theorems/cd7e463f-46b8-5f72-a9c2-2fae3c2b7506
-- title:
--   Theta Inverse Lemmas: gram change
-- statement:
--   The Theta Inverse Lemmas construction uses the gram change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L209-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L209-L227

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
open scoped Matrix
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem Formalism.L2.KerInert.ThetaInverseLemmas.gram_change (σ : ℂ_[p] →+* ℂ_[p]) (hσ : IsConjP D lam σ) {N N' r : ℕ}
    (b b' : Fin r → Matrix (Fin N') (Fin N) D.host.E) (Q : Fin r → Fin r → D.host.E)
    (hQK : ∀ i j, Q i j ∈ D.host.K) (hb' : ∀ j, b' j = ∑ i, Q i j • b i) :
    (Matrix.of fun m n => lamC lam (D.host.φ₀ ((hYY D (b' m) (b' n) : D.host.K) : D.host.E))) =
      (Matrix.of fun m n => lamC lam (D.host.φ₀ (Q n m))) *
        (Matrix.of fun m n => lamC lam (D.host.φ₀ ((hYY D (b m) (b n) : D.host.K) : D.host.E))) *
        ((Matrix.of fun m n => lamC lam (D.host.φ₀ (Q n m))).map σ)ᵀ := by sorry
