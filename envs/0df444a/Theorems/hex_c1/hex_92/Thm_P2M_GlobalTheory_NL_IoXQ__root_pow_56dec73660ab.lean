-- Prove2me | Theorems.hex_c1.hex_92.Thm_P2M_GlobalTheory_NL_IoXQ__root_pow_56dec73660ab
-- name    : P2M_GlobalTheory_NL_IoXQ__root_pow_56dec73660ab
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:50.339728+00:00
-- url     : https://prove2.me/theorems/c192d35e-835f-5f7c-bf07-9d46114800d3
-- title:
--   P2 M Global Theory NL Io XQ  root pow 56dec73660ab: P2 M Global Theory NL Io XQ  root pow 56dec73660ab
-- statement:
--   The P2 M Global Theory NL Io XQ  root pow 56dec73660ab construction uses the P2 M Global Theory NL Io XQ  root pow 56dec73660ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionXQFrobenius.lean#L119-L127

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IoXQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL PowerSeries

theorem P2M_GlobalTheory_NL_IoXQ__root_pow_56dec73660ab {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (k : ℕ) :
    AI.εroot (k + 1) ^ (l ^ k) = AI.ε1 := by sorry

alias «GlobalTheory».«NL».«IoXQ».«εroot_pow» := P2M_GlobalTheory_NL_IoXQ__root_pow_56dec73660ab
