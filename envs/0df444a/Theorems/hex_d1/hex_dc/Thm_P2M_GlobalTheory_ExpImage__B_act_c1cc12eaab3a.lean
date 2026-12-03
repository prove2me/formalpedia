-- Prove2me | Theorems.hex_d1.hex_dc.Thm_P2M_GlobalTheory_ExpImage__B_act_c1cc12eaab3a
-- name    : P2M_GlobalTheory_ExpImage__B_act_c1cc12eaab3a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:34:03.869627+00:00
-- url     : https://prove2.me/theorems/d1dcee0b-59db-53ac-9472-411c5aa66f21
-- title:
--   P2 M Global Theory Exp Image  B act c1cc12eaab3a: P2 M Global Theory Exp Image  B act c1cc12eaab3a
-- statement:
--   The P2 M Global Theory Exp Image  B act c1cc12eaab3a construction uses the P2 M Global Theory Exp Image  B act c1cc12eaab3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMulMemLatIff.lean#L125-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMulMemLatIff.lean#L125-L127

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)

theorem P2M_GlobalTheory_ExpImage__B_act_c1cc12eaab3a (g : GQ l) (b : P.R.B) : P.ιB (P.actQ g b) = P.actQdR g (P.ιB b) := by sorry

alias «GlobalTheory».«ExpImage».«ιB_act» := P2M_GlobalTheory_ExpImage__B_act_c1cc12eaab3a
