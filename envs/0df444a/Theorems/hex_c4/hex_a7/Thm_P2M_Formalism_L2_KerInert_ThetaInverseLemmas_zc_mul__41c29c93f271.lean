-- Prove2me | Theorems.hex_c4.hex_a7.Thm_P2M_Formalism_L2_KerInert_ThetaInverseLemmas_zc_mul__41c29c93f271
-- name    : P2M_Formalism_L2_KerInert_ThetaInverseLemmas_zc_mul__41c29c93f271
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:50.341076+00:00
-- url     : https://prove2.me/theorems/c4a74c4f-8b87-5f96-9ef4-f4c2cdfec6a3
-- title:
--   P2 M Formalism L2 Ker Inert Theta Inverse Lemmas zc mul  41c29c93f271: P2 M Formalism L2 Ker Inert Theta Inverse Lemmas zc mul  41c29c93f271
-- statement:
--   The P2 M Formalism L2 Ker Inert Theta Inverse Lemmas zc mul  41c29c93f271 construction uses the P2 M Formalism L2 Ker Inert Theta Inverse Lemmas zc mul  41c29c93f271 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L80-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/UnitSubstOfLoc.lean#L80-L80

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

theorem P2M_Formalism_L2_KerInert_ThetaInverseLemmas_zc_mul__41c29c93f271 (a b : ℤ_[p]) : zc (a * b) = zc a * zc b := by sorry

alias «Formalism».«L2».«KerInert».«ThetaInverseLemmas».«zc_mul'» := P2M_Formalism_L2_KerInert_ThetaInverseLemmas_zc_mul__41c29c93f271
