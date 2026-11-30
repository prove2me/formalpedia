-- Prove2me | Theorems.hex_60.hex_fd.Thm_P2M_Formalism_MainNotions_BridgeLemma__exists_induced_isometry_W_976c4a19a1ed
-- name    : P2M_Formalism_MainNotions_BridgeLemma__exists_induced_isometry_W_976c4a19a1ed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:00:11.105279+00:00
-- url     : https://prove2.me/theorems/60fdcb94-0882-5271-9669-c8307e60f996
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  exists induced isometry W 976c4a19a1ed: P2 M Formalism Main Notions Bridge Lemma  exists induced isometry W 976c4a19a1ed
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  exists induced isometry W 976c4a19a1ed construction uses the P2 M Formalism Main Notions Bridge Lemma  exists induced isometry W 976c4a19a1ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExistsDecompOrthIsotropicPlus.lean#L104-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/ExistsDecompOrthIsotropicPlus.lean#L104-L160

import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Definitions.hex_f9.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsDecompOrthIsotropicPlus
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
include hT he hz

theorem P2M_Formalism_MainNotions_BridgeLemma__exists_induced_isometry_W_976c4a19a1ed (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hσ : σ ∈ stabF D F0) :
    ∃ γ ∈ isom (D.sp.X 0).hT, ∀ w, σ (D.sp.iXY 0 w) - D.sp.iXY 0 (γ w) ∈ F0.X := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«exists_induced_isometry_W» := P2M_Formalism_MainNotions_BridgeLemma__exists_induced_isometry_W_976c4a19a1ed
