-- Prove2me | Theorems.hex_6c.hex_e7.Thm_PositivityTheory_Rg_BcB_N3_GL2LinkedPair_sB_two
-- name    : PositivityTheory.Rg.BcB.N3.GL2LinkedPair.sB_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:36.235628+00:00
-- url     : https://prove2.me/theorems/6ce78d0f-df46-56fe-8bc9-b77cc3f861fe
-- title:
--   GL2 Linked Pair: s B two
-- statement:
--   The GL2 Linked Pair construction uses the s B two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/GL2LinkedPair.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/GL2LinkedPair.lean#L70-L76

import Definitions.hex_0f.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2Intertwining
import Definitions.hex_78.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoUnramTwistOfNoInert
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTorusEigenformOfCompactTorusEigenvector
import Definitions.hex_7e.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2LinkedPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.GL2LinkedPair
open PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.Rg.BcB.N3.GL2LinkedPair.sB_two (χs : Fin 2 → kˣ →* ℂˣ) (p : parab k (points (Fin 2))) (z : ℂ) :
    sB χs p z = ((absPow k (1 / 2) (dg p 0) * absPow k (-1 / 2) (dg p 1) * χs 0 (dg p 0) * χs 1 (dg p 1) : ℂˣ) : ℂ) * z := by sorry
