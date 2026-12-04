-- Prove2me | Theorems.hex_7f.hex_17.Thm_GlobalTheory_OneEmbeddingProbe_domInj_of_indep
-- name    : GlobalTheory.OneEmbeddingProbe.domInj_of_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:48:25.072492+00:00
-- url     : https://prove2.me/theorems/7f17a092-27c3-528d-89d0-f0ed36b27a44
-- title:
--   One Embedding Probe: dom Inj of indep
-- statement:
--   The One Embedding Probe construction uses the dom Inj of indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/AdelEqZeroOfOffDom.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/AdelEqZeroOfOffDom.lean#L34-L35

import Mathlib
import Definitions.hex_59.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreExists
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_a2.hex_42.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_MemSSgtOfZeroOnDom
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReadingLinearIndependentAndInjective
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneEmbeddingProbe
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.OneEmbeddingProbe.domInj_of_indep (U : Unf Xo c σ r) (h : RdIndep1 U) : RdDomInj1 U := by sorry
