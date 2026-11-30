-- Prove2me | Theorems.hex_9b.hex_c7.Thm_Formalism_MainNotions_BridgeLemma_packet_iff_local_models
-- name    : Formalism.MainNotions.BridgeLemma.packet_iff_local_models
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:49:43.446571+00:00
-- url     : https://prove2.me/theorems/9bc7ffd7-9d9c-5f1d-9690-4ab88695a595
-- title:
--   Bridge Lemma: packet iff local models
-- statement:
--   The Bridge Lemma construction uses the packet iff local models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L711-L714
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfProductFormula.lean#L711-L714

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices Formalism.MainNotions Formalism.MainNotions.S
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.packet_iff_local_models {Y : TermTie D} (X : TermLocs D Y) (cN : D.what₂.Word → D.what₂.Word → ℝ) (C : ℝ) :
    Stmt D X cN C ↔ (admitted D X cN C → LocalGeneratorsModelsAgree D X cN) := by sorry
