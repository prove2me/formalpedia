-- Prove2me | Theorems.hex_80.hex_4d.Thm_CrystallineSemistableComparison_fac
-- name    : CrystallineSemistableComparison.fac
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:33:49.169718+00:00
-- url     : https://prove2.me/theorems/804d0cb2-562a-5c25-b975-c6aace696d78
-- title:
--   Crystalline Semistable Comparison: fac
-- statement:
--   The Crystalline Semistable Comparison construction uses the fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AbsPhi.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AbsPhi.lean#L106-L110

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_55.hex_29.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
attribute [instance] PerC.ringC PerC.fieldK
variable {R : Per l K}
attribute [instance] Iso.ab Iso.md
variable (G : Model l K → Prop) (C : PerC R) (I : Iso l K C.K₀)

theorem CrystallineSemistableComparison.fac : FactorisationSpanProperty := by sorry
