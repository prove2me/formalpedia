-- Prove2me | Theorems.hex_9b.hex_27.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_v_change
-- name    : Formalism.L2.KerInert.ThetaInverseLemmas.v_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:24:35.574038+00:00
-- url     : https://prove2.me/theorems/9b274876-c5c8-5654-92d0-92c23d9dbd7f
-- title:
--   Theta Inverse Lemmas: v change
-- statement:
--   The Theta Inverse Lemmas construction uses the v change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L264-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L264-L288

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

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

theorem Formalism.L2.KerInert.ThetaInverseLemmas.v_change {N N' r : ℕ} (b b' : Fin r → Matrix (Fin N') (Fin N) D.host.E) (Q : Fin r → Fin r → D.host.E)
    (hQK : ∀ i j, Q i j ∈ D.host.K) (hb' : ∀ j, b' j = ∑ i, Q i j • b i)
    (A A' : Matrix (Fin r) (Fin r) ℂ_[p]) (hdet : A.det ≠ 0)
    (v v' : Fin r → (D.what₂.Tau × Fin N' × Fin N → ℂ_[p]))
    (hv : ∀ i k, v i k = ∑ m, A i m * lamC lam (embT D k.1 (b m k.2.1 k.2.2)))
    (hv' : ∀ i k, v' i k = ∑ m, A' i m * lamC lam (embT D k.1 (b' m k.2.1 k.2.2))) :
    ∀ i k, v' i k = ∑ j, (A' * (Matrix.of fun m n => lamC lam (D.host.φ₀ (Q n m))) * A⁻¹) i j * v j k := by sorry
