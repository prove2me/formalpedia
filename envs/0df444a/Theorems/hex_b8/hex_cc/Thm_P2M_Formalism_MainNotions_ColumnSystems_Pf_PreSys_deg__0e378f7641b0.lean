-- Prove2me | Theorems.hex_b8.hex_cc.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_deg__0e378f7641b0
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_deg__0e378f7641b0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:20:45.474773+00:00
-- url     : https://prove2.me/theorems/b8cc91c6-2f38-5843-acc0-8add7e73da78
-- title:
--   P2 M Formalism Main Notions Column Systems Pf Pre Sys deg  0e378f7641b0: P2 M Formalism Main Notions Column Systems Pf Pre Sys deg  0e378f7641b0
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf Pre Sys deg  0e378f7641b0 construction uses the P2 M Formalism Main Notions Column Systems Pf Pre Sys deg  0e378f7641b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SumMulLe.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SumMulLe.lean#L86-L90

import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
import Definitions.hex_ac.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SumMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mu : ℝ} {β : GlobalTheory X}
  {L : LvDat C0 CE1 CE2 mu X β} {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)} {Std : MonH X}

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_deg__0e378f7641b0 (P : PreSys C0 CE1 CE2 X O w mu β L G Std) (l : X.TT × Bool) :
    P.dR l + ∑ a, P.mult a * P.dg a l = hhDegs X.TT X.aT X.bT l := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«PreSys».«degκ» := P2M_Formalism_MainNotions_ColumnSystems_Pf_PreSys_deg__0e378f7641b0
