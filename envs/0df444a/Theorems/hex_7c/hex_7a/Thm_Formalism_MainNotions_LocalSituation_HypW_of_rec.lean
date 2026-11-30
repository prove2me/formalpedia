-- Prove2me | Theorems.hex_7c.hex_7a.Thm_Formalism_MainNotions_LocalSituation_HypW_of_rec
-- name    : Formalism.MainNotions.LocalSituation.HypW_of_rec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:06:33.293884+00:00
-- url     : https://prove2.me/theorems/7c7a816f-f39e-545b-8414-af83a4b258c3
-- title:
--   Local Situation: Hyp W of rec
-- statement:
--   The Local Situation construction uses the Hyp W of rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalSituation.lean#L155-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalSituation.lean#L155-L158

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_d0.hex_e7.Def_Formalism_WeaklyAdmissibleFiltrations_StatementTor
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalSituation
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
attribute [instance] Sit.grp Sit.topG Sit.fQp Sit.fK₀ Sit.fK Sit.a1 Sit.a2 Sit.a3 Sit.t1
  Sit.rB Sit.rdR Sit.aQB Sit.aKB Sit.tB Sit.aQdR Sit.unramifiedBaseDeRham Sit.aKdR Sit.deRhamFirstCompat Sit.deRhamSecondCompat
  Sit.deRhamThirdCompat Sit.fLL Sit.aLL Sit.topLL Sit.rO Sit.aO Sit.rRA Sit.rRW Sit.aRA Sit.aRW
variable (S : Sit)
variable (E : S.Comparison₂)

theorem Formalism.MainNotions.LocalSituation.HypW_of_rec {S : Sit} {E : S.Comparison₂} {Y : LocLat S.G S.Qp S.LL S.O} {M0 h0 : ℕ}
    (hc : IsCrysOn S S.W.GKs Y) (hj : ∀ a ∈ Jset S Y, -(M0 : ℤ) ≤ a ∧ a ≤ h0)
    (hN : WClauses S E Y M0 h0 (S.W.N Y)) : HypW S E Y M0 h0 := by sorry
