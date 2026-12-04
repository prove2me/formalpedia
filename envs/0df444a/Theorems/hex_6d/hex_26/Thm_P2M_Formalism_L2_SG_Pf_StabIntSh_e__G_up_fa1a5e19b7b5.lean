-- Prove2me | Theorems.hex_6d.hex_26.Thm_P2M_Formalism_L2_SG_Pf_StabIntSh_e__G_up_fa1a5e19b7b5
-- name    : P2M_Formalism_L2_SG_Pf_StabIntSh_e__G_up_fa1a5e19b7b5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:21.195127+00:00
-- url     : https://prove2.me/theorems/6d267fa1-09b5-5658-9d9d-ef20b80a0ed0
-- title:
--   P2 M Formalism L2 SG Pf Stab Int Sh e  G up fa1a5e19b7b5: P2 M Formalism L2 SG Pf Stab Int Sh e  G up fa1a5e19b7b5
-- statement:
--   The P2 M Formalism L2 SG Pf Stab Int Sh e  G up fa1a5e19b7b5 construction uses the P2 M Formalism L2 SG Pf Stab Int Sh e  G up fa1a5e19b7b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L124-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L124-L134

import Mathlib
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_19.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
include hA hs

theorem P2M_Formalism_L2_SG_Pf_StabIntSh_e__G_up_fa1a5e19b7b5 (a b : MatR D) (i j : Fin (D.R.rS + 1)) (hji : j < i) :
    g.e (StabShape.ρG g.e (D.s.atP p).ιE (frFac δ p) a b j i) =
      (γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).1,
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).2) := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabIntSh».«e_ρG_up» := P2M_Formalism_L2_SG_Pf_StabIntSh_e__G_up_fa1a5e19b7b5
