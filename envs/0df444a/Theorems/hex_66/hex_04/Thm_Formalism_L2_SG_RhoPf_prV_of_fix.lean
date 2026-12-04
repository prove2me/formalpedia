-- Prove2me | Theorems.hex_66.hex_04.Thm_Formalism_L2_SG_RhoPf_prV_of_fix
-- name    : Formalism.L2.SG.RhoPf.prV_of_fix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:49:42.363001+00:00
-- url     : https://prove2.me/theorems/660492b1-ba8e-5836-b5c8-8d7f24df8269
-- title:
--   Rho Pf: pr V of fix
-- statement:
--   The Rho Pf construction uses the pr V of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MemLatGmap.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MemLatGmap.lean#L51-L58

import Mathlib
import Definitions.hex_74.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CardAutLzGmap
import Definitions.hex_d6.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemLatGmap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RhoPf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.RhoPf.prV_of_fix (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hgi : g ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hge : ∀ a, g (X.eX a) = X.eX a) (hgf : ∀ a, g (X.fY a) = X.fY a) (v : (VS D).V) :
    prV X (g (prV X v)) = g (prV X v) := by sorry
