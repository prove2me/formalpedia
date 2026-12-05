-- Prove2me | Theorems.hex_c0.hex_28.Thm_GlobalTheory_Mem_WeylDimPos_dimK_kapAt_Wc_pos
-- name    : GlobalTheory.Mem.WeylDimPos.dimK_kapAt_Wc_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:16:06.640052+00:00
-- url     : https://prove2.me/theorems/c028a7ae-3e54-5bab-9329-62f955982d23
-- title:
--   Weyl Dim Pos: dim K kap At Wc pos
-- statement:
--   The Weyl Dim Pos construction uses the dim K kap At Wc pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DimKKapAtWcPos.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DimKKapAtWcPos.lean#L27-L29

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimKKapAtWcPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeylDimPos

theorem GlobalTheory.Mem.WeylDimPos.dimK_kapAt_Wc_pos (D : D7) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau) :
    0 < dimK _ _ (kapAt (Wc D i) σ ρ) := by sorry
