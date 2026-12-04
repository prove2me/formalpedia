-- Prove2me | Theorems.hex_7a.hex_a6.Thm_P2M_GlobalTheory_QNF_toLin__nfMat_eq_sum_nfGen_f5054427b2ee
-- name    : P2M_GlobalTheory_QNF_toLin__nfMat_eq_sum_nfGen_f5054427b2ee
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:01.800435+00:00
-- url     : https://prove2.me/theorems/7aa6ed40-dc0c-53e8-a063-7e7d38249afd
-- title:
--   P2 M Global Theory QNF to Lin  nf Mat eq sum nf Gen f5054427b2ee: P2 M Global Theory QNF to Lin  nf Mat eq sum nf Gen f5054427b2ee
-- statement:
--   The P2 M Global Theory QNF to Lin  nf Mat eq sum nf Gen f5054427b2ee construction uses the P2 M Global Theory QNF to Lin  nf Mat eq sum nf Gen f5054427b2ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ToLinNfMatEqSumNfGen.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ToLinNfMatEqSumNfGen.lean#L13-L42

import Mathlib
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IdxMatNF
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ToLinNfMatEqSumNfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.QNF
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm

theorem P2M_GlobalTheory_QNF_toLin__nfMat_eq_sum_nfGen_f5054427b2ee {E : Type} [Field E] [NumberField E] [StarRing E] (q n c : ℕ) (e : Fin c → ℤ) (z : Fin n → E)
    (y : Fin (n + c) → E) :
    Matrix.toLin' (nfMat n c (q : E) e z) y =
      Loc.inX E n c (fun a => y (Fin.castAdd c a)) + ∑ i, y (Fin.natAdd n i) • nfGen q n c e z i := by sorry

alias «GlobalTheory».«QNF».«toLin'_nfMat_eq_sum_nfGen» := P2M_GlobalTheory_QNF_toLin__nfMat_eq_sum_nfGen_f5054427b2ee
