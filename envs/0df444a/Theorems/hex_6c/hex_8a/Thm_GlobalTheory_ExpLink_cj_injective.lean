-- Prove2me | Theorems.hex_6c.hex_8a.Thm_GlobalTheory_ExpLink_cj_injective
-- name    : GlobalTheory.ExpLink.cj_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:53:34.431986+00:00
-- url     : https://prove2.me/theorems/6c8a3b8a-3ff8-5bfc-9b79-b3344ef2417e
-- title:
--   Exp Link: cj injective
-- statement:
--   The Exp Link construction uses the cj injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineLatticeLinkOfBlockData.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineLatticeLinkOfBlockData.lean#L21-L22

import Mathlib
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithFrobeniusEmbeddingPermCmConjStatement
import Definitions.hex_ed.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineBlockLatticesOverPowerSeriesRingStatement
import Definitions.hex_63.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineLatticeLinkOfBlockData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory GlobalTheory.ExpLink
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.ExpLink.cj_injective : Function.Injective (cj : (E →+* PadicAlgCl l) → (E →+* PadicAlgCl l)) := by sorry
