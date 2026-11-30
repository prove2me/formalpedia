-- Prove2me | Theorems.hex_b1.hex_cd.Thm_P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_isotropic_f07d4a763508
-- name    : P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_isotropic_f07d4a763508
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:53:21.585352+00:00
-- url     : https://prove2.me/theorems/b1cdf367-c2cd-50b4-90fa-c883387cb4df
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  orth embedding mem orth isotropic f07d4a763508: P2 M Formalism Main Notions Bridge Lemma  orth embedding mem orth isotropic f07d4a763508
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  orth embedding mem orth isotropic f07d4a763508 construction uses the P2 M Formalism Main Notions Bridge Lemma  orth embedding mem orth isotropic f07d4a763508 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L53-L54

import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MemSupIsotropicOfDualPairing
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
variable {D : D7} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u) (Λ : LatV D)
include he hz

theorem P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_isotropic_f07d4a763508 (x : (D.sp.X 0).V) : D.sp.iXY 0 x ∈ orth (hS D) (Xsp (lf D F0)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«orth_embedding_mem_orth_isotropic» := P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_isotropic_f07d4a763508
