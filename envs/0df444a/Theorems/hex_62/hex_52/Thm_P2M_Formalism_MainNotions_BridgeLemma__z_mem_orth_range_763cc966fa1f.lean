-- Prove2me | Theorems.hex_62.hex_52.Thm_P2M_Formalism_MainNotions_BridgeLemma__z_mem_orth_range_763cc966fa1f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__z_mem_orth_range_763cc966fa1f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:00:09.76763+00:00
-- url     : https://prove2.me/theorems/6252eec0-60a9-57e1-b53f-1be6747046cf
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  z mem orth range 763cc966fa1f: P2 M Formalism Main Notions Bridge Lemma  z mem orth range 763cc966fa1f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  z mem orth range 763cc966fa1f construction uses the P2 M Formalism Main Notions Bridge Lemma  z mem orth range 763cc966fa1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExistsDecompOrthIsotropicPlus.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExistsDecompOrthIsotropicPlus.lean#L27-L31

import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Definitions.hex_f9.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsDecompOrthIsotropicPlus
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
include hz

theorem P2M_Formalism_MainNotions_BridgeLemma__z_mem_orth_range_763cc966fa1f : F0.z ∈ orth (hS D) (LinearMap.range (D.sp.iXY 0)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«z_mem_orth_range» := P2M_Formalism_MainNotions_BridgeLemma__z_mem_orth_range_763cc966fa1f
