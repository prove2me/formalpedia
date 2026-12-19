-- Prove2me | Theorems.hex_74.hex_fb.Thm_P2M_CrystallineSemistableComparison_Pb_perC_h_k_e7bddc11b64c
-- name    : P2M_CrystallineSemistableComparison_Pb_perC_h_k_e7bddc11b64c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:59:05.795415+00:00
-- url     : https://prove2.me/theorems/74fb67fd-5a92-5820-a343-739ae47b7677
-- title:
--   P2 M Crystalline Semistable Comparison Pb per C h k e7bddc11b64c: P2 M Crystalline Semistable Comparison Pb per C h k e7bddc11b64c
-- statement:
--   The P2 M Crystalline Semistable Comparison Pb per C h k e7bddc11b64c construction uses the P2 M Crystalline Semistable Comparison Pb per C h k e7bddc11b64c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/PerCHk.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/PerCHk.lean#L24-L24

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Definitions.hex_05.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_NormLLtOne
import Definitions.hex_45.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_MapFrobW
import Definitions.hex_9c.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_FrobAlg
import Definitions.hex_4d.hex_9b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PerCHk
import Theorems.hex_46.hex_a4.Thm_P2M_CrystallineSemistableComparison_Pb_G3_perC_h_k_1809b2bc0e0b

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
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem P2M_CrystallineSemistableComparison_Pb_perC_h_k_e7bddc11b64c (r : Res l K) (x : Wc.K₀ l r.k) : r.perC.φ (r.perC.k x) = r.perC.k (Wc.frob₀ l r.k x) := by sorry

alias «CrystallineSemistableComparison».«Pb».«perC_hφk» := P2M_CrystallineSemistableComparison_Pb_perC_h_k_e7bddc11b64c
