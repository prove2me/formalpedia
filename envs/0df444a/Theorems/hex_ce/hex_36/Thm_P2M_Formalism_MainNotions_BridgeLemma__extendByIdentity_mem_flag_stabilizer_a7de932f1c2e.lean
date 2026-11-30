-- Prove2me | Theorems.hex_ce.hex_36.Thm_P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_flag_stabilizer_a7de932f1c2e
-- name    : P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_flag_stabilizer_a7de932f1c2e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:00:22.193254+00:00
-- url     : https://prove2.me/theorems/ce368f76-cd57-590b-9ec9-d841bd11f072
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  extend By Identity mem flag stabilizer a7de932f1c2e: P2 M Formalism Main Notions Bridge Lemma  extend By Identity mem flag stabilizer a7de932f1c2e
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  extend By Identity mem flag stabilizer a7de932f1c2e construction uses the P2 M Formalism Main Notions Bridge Lemma  extend By Identity mem flag stabilizer a7de932f1c2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatticeClassesOfLiftTransitivity.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatticeClassesOfLiftTransitivity.lean#L23-L38

import Definitions.hex_f9.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsDecompOrthIsotropicPlus
import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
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
variable (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include he hz

theorem P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_flag_stabilizer_a7de932f1c2e (γ : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) (hγ : γ ∈ isom (D.sp.X 0).hT) :
    extendByIdentity D γ ∈ stabF D F0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«extendByIdentity_mem_flag_stabilizer» := P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_flag_stabilizer_a7de932f1c2e
