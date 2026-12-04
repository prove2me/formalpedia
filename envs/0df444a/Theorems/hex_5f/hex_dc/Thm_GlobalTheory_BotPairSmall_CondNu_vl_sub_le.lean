-- Prove2me | Theorems.hex_5f.hex_dc.Thm_GlobalTheory_BotPairSmall_CondNu_vl_sub_le
-- name    : GlobalTheory.BotPairSmall.CondNu.vl_sub_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:37:59.772684+00:00
-- url     : https://prove2.me/theorems/5fdcb012-e732-5742-baa8-fabfd750b98f
-- title:
--   Cond Nu: vl sub le
-- statement:
--   The Cond Nu construction uses the vl sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridNuUnitTrivial.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridNuUnitTrivial.lean#L53-L67

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_79.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridNuUnitTrivial
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.BotPairSmall GlobalTheory.BotPairSmall.CondNu
variable {D : D7}
open GlobalTheory.Mem.Col2.SplitChar

theorem GlobalTheory.BotPairSmall.CondNu.vl_sub_le {T : Type} {L : LevCh D T} (P : Places L) {u : (AE D)ˣ}
    (hu : (u : AE D) - 1 ∈ hatId D (condE P * D.host.conj • condE P)) {PP : HeightOneSpectrum (𝓞 D.host.E)}
    (hv : PP.under (𝓞 D.host.F) ∈ P.S0) :
    vl D PP ((u : AE D) - 1) ≤ WithZero.exp (-(condExp P (PP.under (𝓞 D.host.F)) : ℤ)) := by sorry
