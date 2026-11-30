-- Prove2me | Theorems.hex_a6.hex_93.Thm_P2M_Formalism_MainNotions_BridgeLemma__orth_space_posDef_every_place_725f957270ca
-- name    : P2M_Formalism_MainNotions_BridgeLemma__orth_space_posDef_every_place_725f957270ca
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:59:57.227132+00:00
-- url     : https://prove2.me/theorems/a693abd1-a508-57e0-99c0-cf7055a97ee7
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  orth space pos Def every place 725f957270ca: P2 M Formalism Main Notions Bridge Lemma  orth space pos Def every place 725f957270ca
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  orth space pos Def every place 725f957270ca construction uses the P2 M Formalism Main Notions Bridge Lemma  orth space pos Def every place 725f957270ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L66-L71

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include he hz

theorem P2M_Formalism_MainNotions_BridgeLemma__orth_space_posDef_every_place_725f957270ca (hT : 0 < Tu D u) : Cnt.IsPosDef (D.sp.X 0).hT := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«orth_space_posDef_every_place» := P2M_Formalism_MainNotions_BridgeLemma__orth_space_posDef_every_place_725f957270ca
