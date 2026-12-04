-- Prove2me | Theorems.hex_8b.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_subAll_rename
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.subAll_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:15:33.280516+00:00
-- url     : https://prove2.me/theorems/8bfcdb27-c7e9-5cad-9636-f60195e7908d
-- title:
--   Col Val S: sub All rename
-- statement:
--   The Col Val S construction uses the sub All rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L168-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L168-L175

import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.GradedWeylDivisibility

theorem Formalism.L2.GlobalTheoryTheory.ColValS.subAll_rename {K : Type} [Field K] {ι : Type} {n : ℕ} (g : ι → Matrix (Fin n) (Fin n) K) (τ : ι)
    (f : MvPolynomial (Fin n × Fin n) K) :
    subAll g (rename (Prod.mk τ) f) = rename (Prod.mk τ) (rowAct K (g τ).transpose f) := by sorry
