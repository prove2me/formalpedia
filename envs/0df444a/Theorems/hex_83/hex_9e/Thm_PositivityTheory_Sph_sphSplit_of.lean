-- Prove2me | Theorems.hex_83.hex_9e.Thm_PositivityTheory_Sph_sphSplit_of
-- name    : PositivityTheory.Sph.sphSplit_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:01:36.839383+00:00
-- url     : https://prove2.me/theorems/839eb19e-f48f-5aec-ba3c-70958186d429
-- title:
--   Sph: sph Split of
-- statement:
--   The Sph construction uses the sph Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/SphSplitOf.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/SphSplitOf.lean#L218-L223

import Definitions.hex_b9.hex_a4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SplitLoc
import Definitions.hex_44.hex_97.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SphSplitOf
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
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK

theorem PositivityTheory.Sph.sphSplit_of (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (hL : LatSt) : SphSplit := by sorry
