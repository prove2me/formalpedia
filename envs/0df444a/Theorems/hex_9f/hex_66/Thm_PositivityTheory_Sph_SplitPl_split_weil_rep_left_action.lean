-- Prove2me | Theorems.hex_9f.hex_66.Thm_PositivityTheory_Sph_SplitPl_split_weil_rep_left_action
-- name    : PositivityTheory.Sph.SplitPl.split_weil_rep_left_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:38.855706+00:00
-- url     : https://prove2.me/theorems/9f6677c5-529a-518a-b2a4-293208c41515
-- title:
--   Split Pl: split weil rep left action
-- statement:
--   The Split Pl construction uses the split weil rep left action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/SplitLoc.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/SplitLoc.lean#L126-L129

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_25.hex_ca.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFixedSum
import Definitions.hex_f6.hex_94.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_PfDict
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_67.hex_b1.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsExtZ
import Definitions.hex_85.hex_24.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsFull
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_70.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIndicatorFourier
import Definitions.hex_b9.hex_a4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SplitLoc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.SplitPl
open scoped Matrix Topology
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
  GlobalTheory.SplitFlip PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}

theorem PositivityTheory.Sph.SplitPl.split_weil_rep_left_action (α : kˣ →* ℂˣ) (g : GL (Fin n) k) (Φ : Matrix (Fin n) (Fin d) k → ℂ) :
    omB 1 α g 1 Φ = fun Y => apow (gdet g) ((d : ℂ) / 2) * Φ (g.valᵀ * Y) := by sorry
