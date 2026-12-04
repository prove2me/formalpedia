-- Prove2me | Theorems.hex_86.hex_ab.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_tauKc_int
-- name    : Formalism.L2.KerInert.ThetaInverseLemmas.tauKc_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:23:19.032814+00:00
-- url     : https://prove2.me/theorems/86aba367-f02b-59f9-a82f-de6531e6bf67
-- title:
--   Theta Inverse Lemmas: tau Kc int
-- statement:
--   The Theta Inverse Lemmas construction uses the tau Kc int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L31-L34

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

theorem Formalism.L2.KerInert.ThetaInverseLemmas.tauKc_int (n : ℤ) : tauKc D lam (n : D.host.K) = n := by sorry
