-- Prove2me | Theorems.hex_b7.hex_ff.Thm_GlobalTheory_Mem_IdxFin_thImg_fg
-- name    : GlobalTheory.Mem.IdxFin.thImg_fg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:17:45.47048+00:00
-- url     : https://prove2.me/theorems/b7ff64dc-0d42-5355-b246-74cf5418ecd4
-- title:
--   Idx Fin: th Img fg
-- statement:
--   The Idx Fin construction uses the th Img fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdxVanishOffFinite.lean#L110-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdxVanishOffFinite.lean#L110-L133

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_26.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdxVanishOffFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.IdxFin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain

theorem GlobalTheory.Mem.IdxFin.thImg_fg {D : D7} (X : DivX D) (μ : D.what₂.Tup) (j : ℕ)
    (A : Submodule (𝓞 D.what₂.LL) (D.what₂.MtL μ j)) (hA : A.FG) : (Idx.thImg X μ j A).FG := by sorry
