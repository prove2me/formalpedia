-- Prove2me | Theorems.hex_c7.hex_1b.Thm_Formalism_L2_SG_Pf_LsNc5_ge_mem
-- name    : Formalism.L2.SG.Pf.LsNc5.ge_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:35:14.413246+00:00
-- url     : https://prove2.me/theorems/c71b15ee-e56a-514d-84ed-f99b0da40587
-- title:
--   Ls Nc5: ge mem
-- statement:
--   The Ls Nc5 construction uses the ge mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/KapEqParts.lean#L18-L31

import Mathlib
import Definitions.hex_dc.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameZZEqNegT
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F)

theorem Formalism.L2.SG.Pf.LsNc5.ge_mem {g : Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ}
    (hN : InN (X.B.I.ε v) (eV X v) (zV X u v) g) (b : Fin D.R.rS) :
    g *ᵥ eV X v b ∈ Submodule.span ℂ (eV X v '' {c | c.1 < D.R.rS}) := by sorry
