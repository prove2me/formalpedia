-- Prove2me | Theorems.hex_7e.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_roundUpN
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundUpN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:55:28.837489+00:00
-- url     : https://prove2.me/theorems/7e545e08-9b28-4b9e-897b-5a5f0763e70d
-- title:
--   Local Lattice Bases: rnd round Up N
-- statement:
--   The Local Lattice Bases construction uses the rnd round Up N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L224-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L224-L246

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundUpN (Tf : FormsTied D u) (hU : UpNat Tf) (hD : DnNat Tf) (hL : RUpLocM Tf) :
    Formalism.MainNotions.product_first_zeroth_parts.RoundUp D u := by sorry
