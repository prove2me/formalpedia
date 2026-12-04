-- Prove2me | Theorems.hex_99.hex_9d.Thm_P2M_GlobalTheory_PrismS_IoDescent__root_pow_77424aa6648f
-- name    : P2M_GlobalTheory_PrismS_IoDescent__root_pow_77424aa6648f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:29.855536+00:00
-- url     : https://prove2.me/theorems/999d1022-94a4-565a-b9e6-9c0b585abb06
-- title:
--   P2 M Global Theory Prism S Io Descent  root pow 77424aa6648f: P2 M Global Theory Prism S Io Descent  root pow 77424aa6648f
-- statement:
--   The P2 M Global Theory Prism S Io Descent  root pow 77424aa6648f construction uses the P2 M Global Theory Prism S Io Descent  root pow 77424aa6648f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachInclusionPowerSeriesIntoOneTmulAinf.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachInclusionPowerSeriesIntoOneTmulAinf.lean#L105-L110

import Mathlib
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachInclusionPowerSeriesIntoOneTmulAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.PrismS
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PrismS GlobalTheory.PrismS.IoDescent
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_PrismS_IoDescent__root_pow_77424aa6648f {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) : AI.εroot s ^ l ^ s = AI.ε := by sorry

alias «GlobalTheory».«PrismS».«IoDescent».«εroot_pow» := P2M_GlobalTheory_PrismS_IoDescent__root_pow_77424aa6648f
