-- Prove2me | Theorems.hex_78.hex_57.Thm_P2M_GlobalTheory_HWL_IoComm_incl_io___8c66e4c4d2ed
-- name    : P2M_GlobalTheory_HWL_IoComm_incl_io___8c66e4c4d2ed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:23.892188+00:00
-- url     : https://prove2.me/theorems/785723c1-861a-5ed0-ad21-74a3bc52f64b
-- title:
--   P2 M Global Theory HWL Io Comm incl io   8c66e4c4d2ed: P2 M Global Theory HWL Io Comm incl io   8c66e4c4d2ed
-- statement:
--   The P2 M Global Theory HWL Io Comm incl io   8c66e4c4d2ed construction uses the P2 M Global Theory HWL Io Comm incl io   8c66e4c4d2ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionLayerIoCommutesFrobeniusGalois.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionLayerIoCommutesFrobeniusGalois.lean#L68-L71

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionLayerIoCommutesFrobeniusGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoComm
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l} {Γ : GamS P K s LL}
  {R : WSer Γ} (I : IoS AI R)

theorem P2M_GlobalTheory_HWL_IoComm_incl_io___8c66e4c4d2ed (a : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) :
    inclR LL (I.io (letφ R.φ₀ a)) = φRW LL (inclR LL (I.io a)) := by sorry

alias «GlobalTheory».«HWL».«IoComm».«incl_io_φ» := P2M_GlobalTheory_HWL_IoComm_incl_io___8c66e4c4d2ed
