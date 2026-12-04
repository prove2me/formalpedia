-- Prove2me | Theorems.hex_76.hex_e7.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_cont_unc
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cont_unc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:49.896568+00:00
-- url     : https://prove2.me/theorems/76e7793d-bdf1-5d67-82a1-ad3a6b31a3b3
-- title:
--   Local Ramified Levi Restriction: cont unc
-- statement:
--   The Local Ramified Levi Restriction construction uses the cont unc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L105-L106

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cont_unc : Continuous fun (S : Matrix m n k) (x : m × n) => S x.1 x.2 := by sorry
