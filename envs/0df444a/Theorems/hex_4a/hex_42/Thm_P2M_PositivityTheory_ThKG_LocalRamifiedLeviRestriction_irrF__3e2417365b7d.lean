-- Prove2me | Theorems.hex_4a.hex_42.Thm_P2M_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_irrF__3e2417365b7d
-- name    : P2M_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_irrF__3e2417365b7d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:46.761205+00:00
-- url     : https://prove2.me/theorems/4a422e6c-f850-5b03-ad1a-b216c837c6c5
-- title:
--   P2 M Positivity Theory Th KG Local Ramified Levi Restriction irr F  3e2417365b7d: P2 M Positivity Theory Th KG Local Ramified Levi Restriction irr F  3e2417365b7d
-- statement:
--   The P2 M Positivity Theory Th KG Local Ramified Levi Restriction irr F  3e2417365b7d construction uses the P2 M Positivity Theory Th KG Local Ramified Levi Restriction irr F  3e2417365b7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/SlopeTestRemainingChoices.lean#L108-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/SlopeTestRemainingChoices.lean#L108-L142

import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Definitions.hex_a2.hex_88.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_SlopeTestRemainingChoices
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open PositivityTheory.KCo GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}

theorem P2M_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_irrF__3e2417365b7d (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) {ν α : kˣ →* ℂˣ} (hnd : n ≤ d) (hν : USm ν)
    (N : Submodule ℂ (Matrix (Fin n) (Fin d) k → ℂ)) (hA : augF n d ν α ≤ N)
    (hN : ∀ h : GL (Fin d) k, ∀ Φ ∈ N, Φ ∈ GlobalTheory.WeilM.SB (Matrix (Fin n) (Fin d) k) → omB ν α 1 h Φ ∈ N) :
    (∀ Φ, Full Φ → Φ ∈ N) ∨ ∀ Φ ∈ N, Full Φ → Φ ∈ augF n d ν α := by sorry

alias «PositivityTheory».«ThKG».«LocalRamifiedLeviRestriction».«irrF'» := P2M_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_irrF__3e2417365b7d
