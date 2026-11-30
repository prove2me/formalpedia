-- Prove2me | Theorems.hex_9a.hex_49.Thm_PositivityTheory_HtPt_Gd_omHT_fg
-- name    : PositivityTheory.HtPt.Gd.omHT_fg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:28:28.605633+00:00
-- url     : https://prove2.me/theorems/9a497cc7-0ec8-5ad9-92c8-132155098ee3
-- title:
--   Gd: om HT fg
-- statement:
--   The Gd construction uses the om HT fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdChart.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdChart.lean#L56-L62

import Definitions.hex_c4.hex_03.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {C O : Type} [Field C] [CommRing O]
  [Algebra O C] {E : Type} [Field E] [NumberField E]
variable {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  (D : HTChart A K c p R N Ω)
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  {Ω' : Type} [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']

theorem PositivityTheory.HtPt.Gd.omHT_fg [IsNoetherianRing A] (σ : E →+* K) : (D.omHT σ).FG := by sorry
