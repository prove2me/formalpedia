-- Prove2me | Theorems.hex_b4.hex_12.Thm_PositivityTheory_Sph_finSt
-- name    : PositivityTheory.Sph.finSt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:01:19.516564+00:00
-- url     : https://prove2.me/theorems/b4125c11-a83f-54eb-bcb3-27c5f19a2dd1
-- title:
--   Sph: fin St
-- statement:
--   The Sph construction uses the fin St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunFin.lean#L39-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunFin.lean#L39-L76

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_26.hex_88.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
  PositivityTheory.ThK

theorem PositivityTheory.Sph.finSt : FinSt := by sorry
