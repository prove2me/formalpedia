-- Prove2me | Theorems.hex_ca.hex_3e.Thm_GlobalTheory_ResSel_SpanOddPf_spanOdd
-- name    : GlobalTheory.ResSel.SpanOddPf.spanOdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:14:46.055935+00:00
-- url     : https://prove2.me/theorems/ca3ea78e-4de2-534f-b302-f3bf6450a67c
-- title:
--   Span Odd Pf: span Odd
-- statement:
--   The Span Odd Pf construction uses the span Odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L231-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L231-L361

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_cc.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_SkolemNoether
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SpanOddPf
open Matrix
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedNoJump (conjHom conjElt_apply conj_conj conj_symm)
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)

theorem GlobalTheory.ResSel.SpanOddPf.spanOdd : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X)
    (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → SpanOdd i s := by sorry
