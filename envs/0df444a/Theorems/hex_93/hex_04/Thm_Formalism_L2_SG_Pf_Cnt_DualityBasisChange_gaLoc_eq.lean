-- Prove2me | Theorems.hex_93.hex_04.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_gaLoc_eq
-- name    : Formalism.L2.SG.Pf.Cnt.DualityBasisChange.gaLoc_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:56:22.538343+00:00
-- url     : https://prove2.me/theorems/9304aad9-8dc5-5079-afbe-1a8294f7f5db
-- title:
--   Duality Basis Change: ga Loc eq
-- statement:
--   The Duality Basis Change construction uses the ga Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NotIntDensOfSteps.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NotIntDensOfSteps.lean#L107-L112

import Mathlib
import Definitions.hex_db.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensEqZeroOfNotMem
import Definitions.hex_ea.hex_1b.Def_Lemmata_GeneralBFactThirdAltForm_Imports
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
variable {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}

theorem Formalism.L2.SG.Pf.Cnt.DualityBasisChange.gaLoc_eq (L : LocSp D M) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) {T T' : D.host.E}
    (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') :
    GaLoc M δ p T T' (ZhatL (lf D F0) F') = Matrix.of fun a b => (L.H p).h (g0 L δ p F0 F' b) (g0 L δ p F0 F' a) := by sorry
