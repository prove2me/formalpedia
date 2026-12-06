-- Prove2me | Theorems.hex_a4.hex_7d.Thm_GlobalTheory_LoopC_FrEx_cntCl_ExSet_le
-- name    : GlobalTheory.LoopC.FrEx.cntCl_ExSet_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:37:03.173133+00:00
-- url     : https://prove2.me/theorems/a47da98e-77ff-5704-a85a-b2452a0fec43
-- title:
--   Fr Ex: cnt Cl Ex Set le
-- statement:
--   The Fr Ex construction uses the cnt Cl Ex Set le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardExactGramIntegralFrameClassesLe.lean#L177-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardExactGramIntegralFrameClassesLe.lean#L177-L212

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLeStatement
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotentStatement
import Definitions.hex_72.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC GlobalTheory.LoopC.FrEqv
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem GlobalTheory.LoopC.FrEx.cntCl_ExSet_le : ∀ (D : D7) (u u' : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), Stand D u u' → IsBase D u F0 → IsRowLat D F0 Λ → IsSplit D F0 Λ → ∀ (P : LatW D) (Z : GramM D) (s : ℕ) (De Q : ℝ), 1 ≤ s → s ≤ D.R.k → SubOK D (L0X D Λ (lf D F0)) P s De → QOK D u u' Z Q → (cntCl (ExSet D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z P) (TEqv D Λ (lf D F0)) : ℝ≥0∞) ≤ ENNReal.ofReal (frB D s (NT D u) De Q) := by sorry
