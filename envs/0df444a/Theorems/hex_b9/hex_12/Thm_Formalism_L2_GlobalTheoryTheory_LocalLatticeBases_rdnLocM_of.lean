-- Prove2me | Theorems.hex_b9.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rdnLocM_of
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rdnLocM_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:32.266186+00:00
-- url     : https://prove2.me/theorems/b91294cf-e44a-5eb3-9bc9-30bbc0b0a372
-- title:
--   Local Lattice Bases: rdn Loc M of
-- statement:
--   The Local Lattice Bases construction uses the rdn Loc M of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L85-L89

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rdnLocM_of (Tf : FormsTied D u) (h : RDnLoc Tf) : RDnLocM Tf := by sorry
