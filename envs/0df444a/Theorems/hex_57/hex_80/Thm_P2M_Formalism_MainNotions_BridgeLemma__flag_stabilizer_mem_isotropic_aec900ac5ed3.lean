-- Prove2me | Theorems.hex_57.hex_80.Thm_P2M_Formalism_MainNotions_BridgeLemma__flag_stabilizer_mem_isotropic_aec900ac5ed3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__flag_stabilizer_mem_isotropic_aec900ac5ed3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:59:51.331875+00:00
-- url     : https://prove2.me/theorems/5780830c-fff6-5ac9-aa08-1b0cf1b729d9
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  flag stabilizer mem isotropic aec900ac5ed3: P2 M Formalism Main Notions Bridge Lemma  flag stabilizer mem isotropic aec900ac5ed3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  flag stabilizer mem isotropic aec900ac5ed3 construction uses the P2 M Formalism Main Notions Bridge Lemma  flag stabilizer mem isotropic aec900ac5ed3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FlagStabilizerMemIsotropic.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FlagStabilizerMemIsotropic.lean#L25-L28

import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
import Definitions.hex_a7.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FlagStabilizerMemIsotropic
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

theorem P2M_Formalism_MainNotions_BridgeLemma__flag_stabilizer_mem_isotropic_aec900ac5ed3 (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hσ : σ ∈ stabF D F0) (x : (VS D).V) (hx : x ∈ F0.X) :
    σ x ∈ F0.X := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«flag_stabilizer_mem_isotropic» := P2M_Formalism_MainNotions_BridgeLemma__flag_stabilizer_mem_isotropic_aec900ac5ed3
