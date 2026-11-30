-- Prove2me | Theorems.hex_d7.hex_f9.Thm_Formalism_L2_SG_Pf_amat_eq
-- name    : Formalism.L2.SG.Pf.amat_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:29:01.078002+00:00
-- url     : https://prove2.me/theorems/d7f92b5f-834a-58a2-b3a2-83a7fd0a06b5
-- title:
--   Pf: amat eq
-- statement:
--   The Pf construction uses the amat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L412-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L412-L423

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.amat_eq (δ : ∀ p, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1))
    (a : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)) (ha : modPt δ T T' p w = some a) (x y : Fin (D.R.rS + 1))
    (hn : ¬ (x = Fin.last D.R.rS ∧ y = Fin.last D.R.rS)) :
    a.mat x y = rho δ p x * rho δ p y * kap p * (D.s.atP p).ιE (ptMat w x y) := by sorry
