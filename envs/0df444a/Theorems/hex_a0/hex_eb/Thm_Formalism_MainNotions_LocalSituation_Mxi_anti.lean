-- Prove2me | Theorems.hex_a0.hex_eb.Thm_Formalism_MainNotions_LocalSituation_Mxi_anti
-- name    : Formalism.MainNotions.LocalSituation.Mxi_anti
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:29:47.614991+00:00
-- url     : https://prove2.me/theorems/a0eb0f88-4091-598a-be61-867026994e4d
-- title:
--   Local Situation: Mxi anti
-- statement:
--   The Local Situation construction uses the Mxi anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalSituation.lean#L396-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalSituation.lean#L396-L402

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
variable {O G WC : Type} [CommRing O] [Group G] [CommRing WC] [Algebra O WC]
  (AA : Subalgebra O WC) (act : G →* (WC ≃ₐ[O] WC)) (ξ : WCˣ)
variable {AA act ξ}

theorem Formalism.MainNotions.LocalSituation.Mxi_anti (h : XiOK AA act ξ) {a b : ℤ} (hab : a ≤ b) : Mxi AA ξ b ≤ Mxi AA ξ a := by sorry
