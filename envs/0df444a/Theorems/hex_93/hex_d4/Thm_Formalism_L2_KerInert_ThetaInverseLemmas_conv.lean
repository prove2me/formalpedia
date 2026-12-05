-- Prove2me | Theorems.hex_93.hex_d4.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_conv
-- name    : Formalism.L2.KerInert.ThetaInverseLemmas.conv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:28.811287+00:00
-- url     : https://prove2.me/theorems/93d4b70f-1df4-591d-9199-85318a9e0701
-- title:
--   Theta Inverse Lemmas: conv
-- statement:
--   The Theta Inverse Lemmas construction uses the conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L175-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L175-L192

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
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem Formalism.L2.KerInert.ThetaInverseLemmas.conv (σ : ℂ_[p] →+* ℂ_[p]) (hσ : IsConjP D lam σ) (x : ℂ_[p])
    (hx : x ∈ closure (Set.range fun k : D.host.K => lamC lam (D.host.φ₀ (k : D.host.E)))) (hx1 : ‖x‖ ≤ 1) :
    (x, σ x) ∈ OKp D lam := by sorry
