-- Prove2me | Theorems.hex_86.hex_48.Thm_P2M_GlobalTheory_BdRQuot__root_pow_a39398ff4162
-- name    : P2M_GlobalTheory_BdRQuot__root_pow_a39398ff4162
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:34:19.04383+00:00
-- url     : https://prove2.me/theorems/86489157-2a4a-522e-b50a-0ecaaf49172e
-- title:
--   P2 M Global Theory Bd RQuot  root pow a39398ff4162: P2 M Global Theory Bd RQuot  root pow a39398ff4162
-- statement:
--   The P2 M Global Theory Bd RQuot  root pow a39398ff4162 construction uses the P2 M Global Theory Bd RQuot  root pow a39398ff4162 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamFilQuotientXiPowerAinf.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamFilQuotientXiPowerAinf.lean#L109-L114

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BdRQuot
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}

theorem P2M_GlobalTheory_BdRQuot__root_pow_a39398ff4162 (n : ℕ) : AI.εroot (n + 1) ^ l ^ n = AI.ε1 := by sorry

alias «GlobalTheory».«BdRQuot».«εroot_pow» := P2M_GlobalTheory_BdRQuot__root_pow_a39398ff4162
