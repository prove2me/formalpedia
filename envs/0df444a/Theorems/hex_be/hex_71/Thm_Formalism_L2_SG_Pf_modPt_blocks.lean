-- Prove2me | Theorems.hex_be.hex_71.Thm_Formalism_L2_SG_Pf_modPt_blocks
-- name    : Formalism.L2.SG.Pf.modPt_blocks
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:28:33.73416+00:00
-- url     : https://prove2.me/theorems/be71c3d6-b385-5ef6-a2fb-2b1e16f4fb0f
-- title:
--   Pf: mod Pt blocks
-- statement:
--   The Pf construction uses the mod Pt blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L398-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L398-L410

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

theorem Formalism.L2.SG.Pf.modPt_blocks (δ : ∀ p, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D) {n : ℕ} (w : Point D.host.E n)
    (a : Loc.Pt (D.s.atP p).Ep n) (ha : modPt δ T T' p w = some a) :
    a.blocks.map (fun b => ((b.1 : (D.s.atP p).Ep), (b.2 : ℕ))) = mapBlocks (blkTop δ T T' p) 1 w.1 := by sorry
