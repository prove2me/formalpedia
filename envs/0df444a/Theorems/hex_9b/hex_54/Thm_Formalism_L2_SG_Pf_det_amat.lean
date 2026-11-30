-- Prove2me | Theorems.hex_9b.hex_54.Thm_Formalism_L2_SG_Pf_det_amat
-- name    : Formalism.L2.SG.Pf.det_amat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:29:01.626725+00:00
-- url     : https://prove2.me/theorems/9b54c29d-fd70-55f7-82b0-59819aedd637
-- title:
--   Pf: det amat
-- statement:
--   The Pf construction uses the det amat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L436-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L436-L460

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

theorem Formalism.L2.SG.Pf.det_amat (δ : ∀ p, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1))
    (a : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)) (ha : modPt δ T T' p w = some a) :
    a.mat.det = ((∏ x : Fin (D.R.rS + 1), rho δ p x) ^ 2 * kap p ^ (D.R.rS + 1)) *
        (D.s.atP p).ιE (Dmin w (D.R.rS + 1)) +
      (a.mat (Fin.last _) (Fin.last _) - rho δ p D.R.rS * rho δ p D.R.rS * kap p *
        (D.s.atP p).ιE (ptMat w (Fin.last _) (Fin.last _))) *
      (((∏ x : Fin D.R.rS, rho δ p x) ^ 2 * kap p ^ D.R.rS) * (D.s.atP p).ιE (Dmin w D.R.rS)) := by sorry
