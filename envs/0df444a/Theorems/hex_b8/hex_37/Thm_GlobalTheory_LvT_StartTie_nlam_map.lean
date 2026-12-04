-- Prove2me | Theorems.hex_b8.hex_37.Thm_GlobalTheory_LvT_StartTie_nlam_map
-- name    : GlobalTheory.LvT.StartTie.nlam_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:06:11.636323+00:00
-- url     : https://prove2.me/theorems/b8374a3c-4eb9-5577-bbf1-596d3a905967
-- title:
--   Start Tie: nlam map
-- statement:
--   The Start Tie construction uses the nlam map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsForgetsFrames.lean#L248-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsForgetsFrames.lean#L248-L279

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClass
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StartTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {D : D7} {u : D.what₂.Word} {X Y : Ch D u} {e : Fn X 0 ≃ₗ[ℂ] Fn Y 0} {eL : Vl X 0 ≃ₗ[D.what₂.LL] Vl Y 0}

theorem GlobalTheory.LvT.StartTie.nlam_map (w : D.what₂.places.Pl) (hT : Y.A.T = X.A.T) (hemb : ∀ x, Y.fm.emb 0 (eL x) = e (X.fm.emb 0 x))
    (hlat : ∀ x, x ∈ (X.fm.lat 0).L → eL x ∈ (Y.fm.lat 0).L)
    (hNm : ∀ v', ∃ v, ∀ φ ∈ X.fm.Fi 0, e (Nm X 0 v φ) = Nm Y 0 v' (e φ)) (hexp : expT Y w = expT X w)
    (hmem : ∀ φ ∈ X.fm.Fi 0, Uprod X 0 w φ ∈ X.fm.Fi 0)
    (hU : ∀ φ ∈ X.fm.Fi 0, e (Uprod X 0 w φ) = Uprod Y 0 w (e φ)) {x : Vl X 0} (hx : x ∈ Nlam X w) : eL x ∈ Nlam Y w := by sorry
