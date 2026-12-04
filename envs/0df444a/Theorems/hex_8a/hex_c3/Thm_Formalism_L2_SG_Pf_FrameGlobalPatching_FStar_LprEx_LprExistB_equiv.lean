-- Prove2me | Theorems.hex_8a.hex_c3.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LprEx_LprExistB_equiv
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx.LprExistB_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:00:18.797963+00:00
-- url     : https://prove2.me/theorems/8ac3db51-6b9c-5c34-9d06-00b5ff26c2d1
-- title:
--   Lpr Ex: Lpr Exist B equiv
-- statement:
--   The Lpr Ex construction uses the Lpr Exist B equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprExistB.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprExistB.lean#L17-L19

import Mathlib
import Definitions.hex_09.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfD
import Definitions.hex_18.hex_74.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalRelRepFree
import Definitions.hex_12.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalEquivGen
import Definitions.hex_c6.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprExistB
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprEx.LprExistB_equiv {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : IsRowLat D F0 Λ) :
    Equivalence (Formalism.L2.SG.Corank.ScalRelD D u' F0 Λ) := by sorry
