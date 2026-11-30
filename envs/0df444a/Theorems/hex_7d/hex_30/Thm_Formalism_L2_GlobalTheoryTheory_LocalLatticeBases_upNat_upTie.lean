-- Prove2me | Theorems.hex_7d.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_upNat_upTie
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.upNat_upTie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:36.603428+00:00
-- url     : https://prove2.me/theorems/7d30181a-7f44-5c5d-b857-3d11df8d0732
-- title:
--   Local Lattice Bases: up Nat up Tie
-- statement:
--   The Local Lattice Bases construction uses the up Nat up Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L300-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L300-L304

import Definitions.hex_a6.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RndLinkAdmTOf
import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.upNat_upTie (Tf : FormsTied D u) (h : UpNat Tf) (i : ℕ) (hi : i ≤ D.R.m) :
    UpTie (Tf.lv i hi) (Tf.cls i hi) (Tf.val i hi) := by sorry
