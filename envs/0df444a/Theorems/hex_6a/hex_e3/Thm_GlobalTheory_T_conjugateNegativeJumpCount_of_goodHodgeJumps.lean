-- Prove2me | Theorems.hex_6a.hex_e3.Thm_GlobalTheory_T_conjugateNegativeJumpCount_of_goodHodgeJumps
-- name    : GlobalTheory.T.conjugateNegativeJumpCount_of_goodHodgeJumps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:29:27.144849+00:00
-- url     : https://prove2.me/theorems/6ae3c443-7caa-5484-a46d-188531b2bcbe
-- title:
--   T: conjugate Negative Jump Count of good Hodge Jumps
-- statement:
--   The T construction uses the conjugate Negative Jump Count of good Hodge Jumps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugateNegativeJumpCountOfGoodHodgeJumpsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjugateNegativeJumpCountOfGoodHodgeJumpsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_a6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateNegativeJumpCountOfGoodHodgeJumps
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_57.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateNegativeJumpCountOfGoodHodgeJumpsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjugateNegativeJumpCount_of_goodHodgeJumps : ∀ (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i), ∀ (ι : FractionRing (D.ntw.O0 i) →+* ℂ) (J : (D.host.E →+* ℂ) → Multiset ℤ), HodgeL bkP i s → JumpsAre bkP i s ι J → GoodJ D J → NegCount bkP i s := by sorry
