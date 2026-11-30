-- Prove2me | Theorems.hex_5f.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__mem_perpS_iff_mem_orth_fc4f7a8d5f1a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mem_perpS_iff_mem_orth_fc4f7a8d5f1a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:00:06.201399+00:00
-- url     : https://prove2.me/theorems/5fc4cace-d9f7-5e6d-ba1f-761a560199c7
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mem perp S iff mem orth fc4f7a8d5f1a: P2 M Formalism Main Notions Bridge Lemma  mem perp S iff mem orth fc4f7a8d5f1a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mem perp S iff mem orth fc4f7a8d5f1a construction uses the P2 M Formalism Main Notions Bridge Lemma  mem perp S iff mem orth fc4f7a8d5f1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FlagStabilizerMemIsotropic.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FlagStabilizerMemIsotropic.lean#L16-L18

import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
import Definitions.hex_a7.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FlagStabilizerMemIsotropic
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (hT : Tu D u ≠ 0) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)

theorem P2M_Formalism_MainNotions_BridgeLemma__mem_perpS_iff_mem_orth_fc4f7a8d5f1a (y : (VS D).V) : y ∈ perpS (VS D) F0.X ↔ y ∈ orth (hS D) F0.X := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mem_perpS_iff_mem_orth» := P2M_Formalism_MainNotions_BridgeLemma__mem_perpS_iff_mem_orth_fc4f7a8d5f1a
