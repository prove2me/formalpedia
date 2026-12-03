-- Prove2me | Theorems.hex_b7.hex_9e.Thm_P2M_GlobalTheory_ExpImage_io___mem_6ef4c2efe3e1
-- name    : P2M_GlobalTheory_ExpImage_io___mem_6ef4c2efe3e1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:34:09.232065+00:00
-- url     : https://prove2.me/theorems/b79ecbcd-4b94-54ce-ab76-dc9b89684e74
-- title:
--   P2 M Global Theory Exp Image io   mem 6ef4c2efe3e1: P2 M Global Theory Exp Image io   mem 6ef4c2efe3e1
-- statement:
--   The P2 M Global Theory Exp Image io   mem 6ef4c2efe3e1 construction uses the P2 M Global Theory Exp Image io   mem 6ef4c2efe3e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMulMemLatIff.lean#L136-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMulMemLatIff.lean#L136-L136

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

theorem P2M_GlobalTheory_ExpImage_io___mem_6ef4c2efe3e1 : io AI AI.ξ ∈ FilB P 1 := by sorry

alias «GlobalTheory».«ExpImage».«io_ξ_mem» := P2M_GlobalTheory_ExpImage_io___mem_6ef4c2efe3e1
