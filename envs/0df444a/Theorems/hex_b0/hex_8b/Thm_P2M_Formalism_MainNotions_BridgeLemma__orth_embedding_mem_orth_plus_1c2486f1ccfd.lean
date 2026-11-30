-- Prove2me | Theorems.hex_b0.hex_8b.Thm_P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_plus_1c2486f1ccfd
-- name    : P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_plus_1c2486f1ccfd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:18:29.518569+00:00
-- url     : https://prove2.me/theorems/b08b4412-7116-5714-8070-7c2d02716d76
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  orth embedding mem orth plus 1c2486f1ccfd: P2 M Formalism Main Notions Bridge Lemma  orth embedding mem orth plus 1c2486f1ccfd
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  orth embedding mem orth plus 1c2486f1ccfd construction uses the P2 M Formalism Main Notions Bridge Lemma  orth embedding mem orth plus 1c2486f1ccfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/OrthLatticeIsIntegralOfUnimodular.lean#L33-L47

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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

theorem P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_plus_1c2486f1ccfd (x : (D.sp.X 0).V) : D.sp.iXY 0 x ∈ orth (hS D) (Xplus (lf D F0)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«orth_embedding_mem_orth_plus» := P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_plus_1c2486f1ccfd
