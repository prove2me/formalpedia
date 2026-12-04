-- Prove2me | Theorems.hex_cd.hex_27.Thm_Formalism_L2_SG_RealObj_SpanPreservation_inN_inv
-- name    : Formalism.L2.SG.RealObj.SpanPreservation.inN_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:19:02.925396+00:00
-- url     : https://prove2.me/theorems/cd27eeec-b0d0-5366-904b-ca2e73308621
-- title:
--   Span Preservation: in N inv
-- statement:
--   The Span Preservation construction uses the in N inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SpanPreservation.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SpanPreservation.lean#L30-L37

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.SpanPreservation
open Formalism.L2.SG.HidaSetting

theorem Formalism.L2.SG.RealObj.SpanPreservation.inN_inv {n r : ℕ} (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (g gi : Matrix (Fin n) (Fin n) ℂ)
    (h1 : gi * g = 1) (hg : InN ε e z g) : InN ε e z gi := by sorry
