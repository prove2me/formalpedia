-- Prove2me | Theorems.hex_66.hex_96.Thm_PositivityTheory_ThK_SplitAsm_oneMaps_p
-- name    : PositivityTheory.ThK.SplitAsm.oneMaps_p
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:14:16.293606+00:00
-- url     : https://prove2.me/theorems/6696825c-032e-5372-977a-72989923a130
-- title:
--   Split Asm: one Maps p
-- statement:
--   The Split Asm construction uses the one Maps p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L27-L28

import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitAsm
import Definitions.hex_0d.hex_de.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
open PositivityTheory.KCo PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitDict PositivityTheory.ThK ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
attribute [local instance] PositivityTheory.ThK.SplitAsm.measFv
attribute [local instance] PositivityTheory.ThK.SplitAsm.borelFv

theorem PositivityTheory.ThK.SplitAsm.oneMaps_p (v : Pl F) (P : Type) [AddCommGroup P] [Module ℂ P] p p' :
    (oneMaps (a := a) (a' := a') v P p p').p v = p := by sorry
