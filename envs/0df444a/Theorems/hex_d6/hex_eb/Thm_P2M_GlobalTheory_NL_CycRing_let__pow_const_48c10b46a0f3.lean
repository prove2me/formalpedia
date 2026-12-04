-- Prove2me | Theorems.hex_d6.hex_eb.Thm_P2M_GlobalTheory_NL_CycRing_let__pow_const_48c10b46a0f3
-- name    : P2M_GlobalTheory_NL_CycRing_let__pow_const_48c10b46a0f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:06.691399+00:00
-- url     : https://prove2.me/theorems/d6eb213a-7d3a-5edb-9dbe-41718c446cc2
-- title:
--   P2 M Global Theory NL Cyc Ring let  pow const 48c10b46a0f3: P2 M Global Theory NL Cyc Ring let  pow const 48c10b46a0f3
-- statement:
--   The P2 M Global Theory NL Cyc Ring let  pow const 48c10b46a0f3 construction uses the P2 M Global Theory NL Cyc Ring let  pow const 48c10b46a0f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingsCyclotomic.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingsCyclotomic.lean#L13-L21

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CycRing

theorem P2M_GlobalTheory_NL_CycRing_let__pow_const_48c10b46a0f3 {O : Type} [CommRing O] {n : ℕ} (f : PowerSeries O →ₐ[O] PowerSeries O)
    (k : ℕ) (c : PowerSeries O) :
    (letφ (n := n) f ^ k) (fun _ => c) = fun _ => (f ^ k) c := by sorry

alias «GlobalTheory».«NL».«CycRing».«letφ_pow_const» := P2M_GlobalTheory_NL_CycRing_let__pow_const_48c10b46a0f3
