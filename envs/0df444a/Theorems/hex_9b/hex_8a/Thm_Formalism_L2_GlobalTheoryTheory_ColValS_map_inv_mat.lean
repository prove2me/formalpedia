-- Prove2me | Theorems.hex_9b.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_map_inv_mat
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.map_inv_mat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:34:21.686133+00:00
-- url     : https://prove2.me/theorems/9b8aeb47-f685-5cd9-86aa-a8f2614c6791
-- title:
--   Col Val S: map inv mat
-- statement:
--   The Col Val S construction uses the map inv mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GramNDetNe.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GramNDetNe.lean#L14-L17

import Definitions.hex_e1.hex_b4.Def_Formalism_LocalToGlobal_GlobalTheory_SigDEqStar
import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
import Definitions.hex_64.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_GramNDetNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.ColValS.map_inv_mat {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    A⁻¹.map f = (A.map f)⁻¹ := by sorry
