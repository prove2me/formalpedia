-- Prove2me | Theorems.hex_62.hex_87.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc__Q_pow_820655ffec0b
-- name    : P2M_GlobalTheory_HWL_Cmp_OpenDisc__Q_pow_820655ffec0b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:15.799169+00:00
-- url     : https://prove2.me/theorems/62871fa0-34ef-5f54-8c78-8761e4774f4a
-- title:
--   P2 M Global Theory HWL Cmp Open Disc  Q pow 820655ffec0b: P2 M Global Theory HWL Cmp Open Disc  Q pow 820655ffec0b
-- statement:
--   The P2 M Global Theory HWL Cmp Open Disc  Q pow 820655ffec0b construction uses the P2 M Global Theory HWL Cmp Open Disc  Q pow 820655ffec0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L208-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L208-L211

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.OpenDisc
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {n : ℕ}
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}

theorem P2M_GlobalTheory_HWL_Cmp_OpenDisc__Q_pow_820655ffec0b (P : LocPrime l) (s : ℕ) : P.ζQ s ^ l ^ s = 1 := by sorry

alias «GlobalTheory».«HWL».«Cmp».«OpenDisc».«ζQ_pow» := P2M_GlobalTheory_HWL_Cmp_OpenDisc__Q_pow_820655ffec0b
