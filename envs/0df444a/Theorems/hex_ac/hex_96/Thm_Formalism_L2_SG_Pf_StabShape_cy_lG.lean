-- Prove2me | Theorems.hex_ac.hex_96.Thm_Formalism_L2_SG_Pf_StabShape_cy_lG
-- name    : Formalism.L2.SG.Pf.StabShape.cy_lG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:27:37.3705+00:00
-- url     : https://prove2.me/theorems/ac961eee-cba5-53ed-9672-8c1ec567081c
-- title:
--   Stab Shape: cy l G
-- statement:
--   The Stab Shape construction uses the cy l G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L80-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabMul.lean#L80-L88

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

theorem Formalism.L2.SG.Pf.StabShape.cy_lG (e : K ≃ₐ[F] F × F) (ι : E →+* K) (Dd : Fin (r + 1) → K) (a b : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    cy e (lG e ι Dd a b) = Matrix.diagonal (fun i => (e (Dd i)).2) *
      ((sgnE E r * b * sgnE E r).map ((RingHom.snd F F).comp ((e : K →+* F × F).comp ι)))ᵀ *
        Matrix.diagonal (fun i => ((e (Dd i)).2)⁻¹) := by sorry
