-- Prove2me | Theorems.hex_9a.hex_2e.Thm_CrystallineSemistableComparison_Inj_not_isU_zero
-- name    : CrystallineSemistableComparison.Inj.not_isU_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:29:50.285852+00:00
-- url     : https://prove2.me/theorems/9a2e66a4-78a4-5f08-89d1-894613fd2731
-- title:
--   Inj: not is U zero
-- statement:
--   The Inj construction uses the not is U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/MemOfMulIsU.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/MemOfMulIsU.lean#L21-L24

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_97.hex_0e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ExistsWeightBasisFiltration
import Definitions.hex_2a.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_FilRZero
import Definitions.hex_25.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_MemOfMulIsU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K}

theorem CrystallineSemistableComparison.Inj.not_isU_zero : ¬ R.IsU 0 := by sorry
