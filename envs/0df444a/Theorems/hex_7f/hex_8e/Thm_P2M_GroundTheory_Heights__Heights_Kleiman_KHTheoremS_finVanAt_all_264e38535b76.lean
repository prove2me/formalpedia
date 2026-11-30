-- Prove2me | Theorems.hex_7f.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_all_264e38535b76
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_all_264e38535b76
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:47.302054+00:00
-- url     : https://prove2.me/theorems/7f8ea64a-385b-5dbe-9497-e9fe0257c98c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At all 264e38535b76: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At all 264e38535b76
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At all 264e38535b76 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S fin Van At all 264e38535b76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremS.lean#L66-L73

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_all_264e38535b76 (hFree : KH.TheoremSFreeStatement) (hSES : KH.CechSESStatement)
    (hPF : KH.PrimeFiltStatement) (hS : IsNoetherianRing S) (n : ℕ) : FinVanAt S K ι n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«finVanAt_all» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_all_264e38535b76
