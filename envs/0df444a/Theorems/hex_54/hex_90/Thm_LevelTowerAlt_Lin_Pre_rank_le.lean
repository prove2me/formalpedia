-- Prove2me | Theorems.hex_54.hex_90.Thm_LevelTowerAlt_Lin_Pre_rank_le
-- name    : LevelTowerAlt.Lin.Pre.rank_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:30:23.218906+00:00
-- url     : https://prove2.me/theorems/54905b62-d4d5-5ddf-becf-879c7df2a9c0
-- title:
--   Pre: rank le
-- statement:
--   The Pre construction uses the rank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IntValSmul.lean#L148-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IntValSmul.lean#L148-L165

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_39.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OrthogonalMetricHermitianBundle
import Definitions.hex_89.hex_99.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IntValSmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights TensorProduct
noncomputable section
open LevelTowerAlt LevelTowerAlt.Lin
variable {E L Ψ : Type} [Field E] [NumberField E] [Field L] [NumberField L] {V : Type} [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
variable {V₀ : Type} [AddCommGroup V₀] [Module (𝓞 L) V₀] {B : HermitianBundle.{0} L} (P : Pre E L Ψ V V₀ B)
include P

theorem LevelTowerAlt.Lin.Pre.rank_le [Module.Finite L V] : Module.finrank (𝓞 L) B.carrier ≤ Module.finrank L V := by sorry
