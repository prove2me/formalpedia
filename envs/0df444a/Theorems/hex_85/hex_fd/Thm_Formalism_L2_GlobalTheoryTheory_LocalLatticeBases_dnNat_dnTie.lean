-- Prove2me | Theorems.hex_85.hex_fd.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_dnNat_dnTie
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.dnNat_dnTie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:38.870347+00:00
-- url     : https://prove2.me/theorems/85fdfcab-19d7-56c3-8ebc-e3cb62807251
-- title:
--   Local Lattice Bases: dn Nat dn Tie
-- statement:
--   The Local Lattice Bases construction uses the dn Nat dn Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L308-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L308-L312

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.dnNat_dnTie (Tf : FormsTied D u) (h : DnNat Tf) (i : ℕ) (hi : i ≤ D.R.m) :
    DnTie (Tf.lv i hi) (Tf.cls i hi) (Tf.val i hi) := by sorry
