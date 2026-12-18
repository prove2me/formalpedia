-- Prove2me | Theorems.hex_75.hex_39.Thm_GlobalTheory_FlatSplit_flat_alt
-- name    : GlobalTheory.FlatSplit.flat_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:59:17.278485+00:00
-- url     : https://prove2.me/theorems/7539caf6-6468-52f2-bf91-933db4c2fb3a
-- title:
--   Flat Split: flat alt
-- statement:
--   The Flat Split construction uses the flat alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/FlatAtOfSplitCovering.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/FlatAtOfSplitCovering.lean#L93-L102

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_32.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundOfAnchor
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_13.hex_7b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_UnramifiedPointsAtDeepLevel
import Definitions.hex_11.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundOfAnchorStatement
import Definitions.hex_6c.hex_9a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_FlatAtOfSplitCovering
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.FlatLine GlobalTheory.FlatTw
open GlobalTheory GlobalTheory.FlatSplit

theorem GlobalTheory.FlatSplit.flat_alt : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → DeepGood → FlatDeg → Anchor → Flat := by sorry
