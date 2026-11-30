-- Prove2me | Theorems.hex_8d.hex_8e.Thm_P2M_CrystallineSemistableComparison_Inj_isU___b356a19bfdcb
-- name    : P2M_CrystallineSemistableComparison_Inj_isU___b356a19bfdcb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:36.677223+00:00
-- url     : https://prove2.me/theorems/8d8e96e3-c802-5a38-8945-21cc7219c82f
-- title:
--   P2 M Crystalline Semistable Comparison Inj is U   b356a19bfdcb: P2 M Crystalline Semistable Comparison Inj is U   b356a19bfdcb
-- statement:
--   The P2 M Crystalline Semistable Comparison Inj is U   b356a19bfdcb construction uses the P2 M Crystalline Semistable Comparison Inj is U   b356a19bfdcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/MemOfMulIsU.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/MemOfMulIsU.lean#L32-L34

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

theorem P2M_CrystallineSemistableComparison_Inj_isU___b356a19bfdcb (hR : R.Facts) (g : K.fixingSubgroup) {x : R.B} (h : R.IsU x) : R.IsU (R.σ g x) := by sorry

alias «CrystallineSemistableComparison».«Inj».«isU_σ» := P2M_CrystallineSemistableComparison_Inj_isU___b356a19bfdcb
