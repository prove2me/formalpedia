-- Prove2me | Theorems.hex_97.hex_21.Thm_PositivityTheory_Rg_BcB_N3_Pse_sphEmb_of
-- name    : PositivityTheory.Rg.BcB.N3.Pse.sphEmb_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:09:47.681485+00:00
-- url     : https://prove2.me/theorems/972171e2-e73a-5af4-bde6-597be0694578
-- title:
--   Pse: sph Emb of
-- statement:
--   The Pse construction uses the sph Emb of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/PseAsm.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/PseAsm.lean#L9-L13

import Definitions.hex_ed.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseSat
import Definitions.hex_a1.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
open PositivityTheory.Rg.BcB.N3 GlobalTheory.SmGL
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.BcB.N3.Pse.sphEmb_of (hG : GL2SphericalSwap k) (hS : StageLift k) (hE : ExpSph k) (hP : SatPerm k) (hB : Bubble k) : SphEmb k := by sorry
