-- Prove2me | Theorems.hex_b2.hex_bd.Thm_Formalism_L2_Pj_regularity_R2_extended_points
-- name    : Formalism.L2.Pj.regularity_R2_extended_points
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:38:55.509968+00:00
-- url     : https://prove2.me/theorems/b2bd38c4-443f-55ff-bafc-5abc68cc53da
-- title:
--   Pj: regularity R2 extended points
-- statement:
--   The Pj construction uses the regularity R2 extended points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RegXInst.lean#L39-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RegXInst.lean#L39-L94

import Definitions.hex_58.hex_cb.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegralExtensionOfRegR1
import Definitions.hex_9c.hex_0c.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAtExtExtAll
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)

theorem Formalism.L2.Pj.regularity_R2_extended_points :
    RegularityR2 (recPJ h j hj) (extAll h j hj)
      (fun {wL} {n} gens => NoCommonZero (T.Q.Xo j) T.Q.c fun i => (gens i).1) := by sorry
