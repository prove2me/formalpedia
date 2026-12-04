-- Prove2me | Theorems.hex_b7.hex_31.Thm_P2M_Formalism_L2_SG_Pf_StabShape_cy__G_5b6690de8339
-- name    : P2M_Formalism_L2_SG_Pf_StabShape_cy__G_5b6690de8339
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:27:41.247653+00:00
-- url     : https://prove2.me/theorems/b731c81c-bc31-5151-8a42-b36bdea36d44
-- title:
--   P2 M Formalism L2 SG Pf Stab Shape cy  G 5b6690de8339: P2 M Formalism L2 SG Pf Stab Shape cy  G 5b6690de8339
-- statement:
--   The P2 M Formalism L2 SG Pf Stab Shape cy  G 5b6690de8339 construction uses the P2 M Formalism L2 SG Pf Stab Shape cy  G 5b6690de8339 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L98-L103

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9a.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Matrix
variable {E F K : Type*} [Field E] [Field F] [CommRing K] [Algebra F K] {r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_StabShape_cy__G_5b6690de8339 (e : K ≃ₐ[F] F × F) (ι : E →+* K) (Dd : Fin (r + 1) → K) (a b : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    cy e (ρG e ι Dd a b) = Matrix.diagonal (fun i => ((e (Dd i)).1)⁻¹) *
      (a.map ((RingHom.snd F F).comp ((e : K →+* F × F).comp ι)))ᵀ * Matrix.diagonal (fun i => (e (Dd i)).1) := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabShape».«cy_ρG» := P2M_Formalism_L2_SG_Pf_StabShape_cy__G_5b6690de8339
