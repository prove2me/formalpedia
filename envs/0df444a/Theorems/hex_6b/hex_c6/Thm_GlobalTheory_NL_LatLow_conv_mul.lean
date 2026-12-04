-- Prove2me | Theorems.hex_6b.hex_c6.Thm_GlobalTheory_NL_LatLow_conv_mul
-- name    : GlobalTheory.NL.LatLow.conv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:47:48.48259+00:00
-- url     : https://prove2.me/theorems/6bc68a74-8bea-527e-865b-4a209cce3317
-- title:
--   Lat Low: conv mul
-- statement:
--   The Lat Low construction uses the conv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeExpansionsStdBelowLevel.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeExpansionsStdBelowLevel.lean#L37-L60

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_4e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZeroStatement
import Definitions.hex_c4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnityStatement
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSumStatement
import Definitions.hex_bd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevel
import Theorems.hex_a2.hex_d6.Thm_GlobalTheory_NL_FullDown_conv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL GlobalTheory.NL.Model
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LatLow
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.LatLow.conv_mul (a b : PowerSeries L) {u : ℤ → M} {m : ℤ} (hm : ∀ k < m, u k = 0) :
    conv (a * b) u = conv a (conv b u) := by sorry
