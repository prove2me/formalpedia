-- Prove2me | Theorems.hex_b9.hex_2d.Thm_PositivityTheory_ThK_SplitLoc_twist_rhoD
-- name    : PositivityTheory.ThK.SplitLoc.twist_rhoD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:22.392846+00:00
-- url     : https://prove2.me/theorems/b92dfc3a-74a7-549d-be0f-48faf9de8596
-- title:
--   Split Loc: twist rho D
-- statement:
--   The Split Loc construction uses the twist rho D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/InducedVanishOfVanishOnIntegral.lean#L83-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/InducedVanishOfVanishOnIntegral.lean#L83-L105

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a a' : ℕ}

theorem PositivityTheory.ThK.SplitLoc.twist_rhoD (α β : kˣ →* ℂˣ) (g : Levi k (Two (Fin a) (Fin a'))) (x : ℂ ⊗[ℂ] ℂ) :
    twist (rhoD a a' α β) (deltaHalf k (Two (Fin a) (Fin a'))) g x =
      indFac a a' α β (GeneralLinearGroup.det (g false)) (GeneralLinearGroup.det (g true)) • x := by sorry
