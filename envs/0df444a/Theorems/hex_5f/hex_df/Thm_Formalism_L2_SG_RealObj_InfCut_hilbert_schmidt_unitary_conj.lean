-- Prove2me | Theorems.hex_5f.hex_df.Thm_Formalism_L2_SG_RealObj_InfCut_hilbert_schmidt_unitary_conj
-- name    : Formalism.L2.SG.RealObj.InfCut.hilbert_schmidt_unitary_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:16:19.515154+00:00
-- url     : https://prove2.me/theorems/5fdf8809-943c-53ea-885d-14bbd2b89d5c
-- title:
--   Inf Cut: hilbert schmidt unitary conj
-- statement:
--   The Inf Cut construction uses the hilbert schmidt unitary conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L245-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L245-L253

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.RealObj.InfCut.hilbert_schmidt_unitary_conj (u u' : D.what₂.Word) (A : X.Vpi u' →L[ℂ] X.Vpi u) (s s' : X.B.I.Ginf)
    (hs : s ∈ X.SinfU u) (hs' : s' ∈ X.SinfU u') (c : ℂ) (hc : ‖c‖ = 1) :
    hs2 (c • ((X.piU u s).comp (A.comp (X.piU u' s'⁻¹)))) = hs2 A := by sorry
