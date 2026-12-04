-- Prove2me | Theorems.hex_89.hex_66.Thm_Formalism_L2_SG_Pf_StabIntSh_locEntry_iff_G
-- name    : Formalism.L2.SG.Pf.StabIntSh.locEntry_iff_G
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:05:06.773092+00:00
-- url     : https://prove2.me/theorems/8966c875-97fe-5e6b-a8e5-60eea307f206
-- title:
--   Stab Int Sh: loc Entry iff G
-- statement:
--   The Stab Int Sh construction uses the loc Entry iff G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L208-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfG.lean#L208-L225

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

theorem Formalism.L2.SG.Pf.StabIntSh.locEntry_iff_G (hQ : QLocG D) (a b : MatR D) (i j : Fin (D.R.rS + 1)) (hji : j < i) :
    (LocMem D p (ddPow D (i.val - j.val)) (a i j) ∧ LocMem D p (ddPow D (i.val - j.val)) (bt D b j i) ∧
      LocMem D p (qdPow D (i.val - j.val)) (a i j - D.conjF (bt D b j i))) ↔
    ((γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).1 ∈ 𝒪[(D.s.atP p).Fp] ∧
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).2 ∈ 𝒪[(D.s.atP p).Fp]) ∧
      (γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).1 ∈ 𝒪[(D.s.atP p).Fp] ∧
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).2 ∈ 𝒪[(D.s.atP p).Fp]) ∧
      (∃ t ∈ 𝒪[(D.s.atP p).Fp], γp δ p ^ (i.val - j.val) * ((g.e ((D.s.atP p).ιE (a i j))).1 -
        (g.e ((D.s.atP p).ιE (bt D b j i))).2) = (g.q : (D.s.atP p).Fp) * t) ∧
      (∃ t ∈ 𝒪[(D.s.atP p).Fp], γp δ p ^ (i.val - j.val) * ((g.e ((D.s.atP p).ιE (a i j))).2 -
        (g.e ((D.s.atP p).ιE (bt D b j i))).1) = (g.q : (D.s.atP p).Fp) * t)) := by sorry
