-- Prove2me | Theorems.hex_a6.hex_07.Thm_Formalism_L2_G_Cmp_range_cmp
-- name    : Formalism.L2.G.Cmp.range_cmp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:47:09.857547+00:00
-- url     : https://prove2.me/theorems/a6077574-7edc-51f7-b88c-25c77e243c92
-- title:
--   Cmp: range cmp
-- statement:
--   The Cmp construction uses the range cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L249-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L249-L259

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {D : D7} (c : LatCmp D)

theorem Formalism.L2.G.Cmp.range_cmp (h : ValRat c) u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (F : (D.gat u w hg).Fn) :
    (∃ x, c.cmp u w hg x = F) ↔
      F ∈ Submodule.span (D.gat u w hg).Kf ((D.gat u w hg).M : Set (D.gat u w hg).Fn) ∧
        RatFn (D.gat u w hg) (c.embW u w hg) F := by sorry
