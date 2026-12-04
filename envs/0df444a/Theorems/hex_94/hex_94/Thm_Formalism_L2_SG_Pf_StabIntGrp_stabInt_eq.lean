-- Prove2me | Theorems.hex_94.hex_94.Thm_Formalism_L2_SG_Pf_StabIntGrp_stabInt_eq
-- name    : Formalism.L2.SG.Pf.StabIntGrp.stabInt_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:34:34.94987+00:00
-- url     : https://prove2.me/theorems/9494c4c2-e065-5759-beeb-52e18a6c5957
-- title:
--   Stab Int Grp: stab Int eq
-- statement:
--   The Stab Int Grp construction uses the stab Int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfGrp.lean#L196-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfGrp.lean#L196-L198

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_1c.hex_be.Def_Lemmata_GeneralBFactRightBisAlt_Imports
import Definitions.hex_76.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfGrp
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word) (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
  (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (w : Point D.host.E (D.R.rS + 1))

theorem Formalism.L2.SG.Pf.StabIntGrp.stabInt_eq : stabInt D u u' δ M w = stabIntGrp D u u' δ M w := by sorry
