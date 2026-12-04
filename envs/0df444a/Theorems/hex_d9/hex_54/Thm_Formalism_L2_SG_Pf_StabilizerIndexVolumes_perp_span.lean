-- Prove2me | Theorems.hex_d9.hex_54.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_perp_span
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.perp_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:39:54.185503+00:00
-- url     : https://prove2.me/theorems/d954cb45-b21f-521b-8e18-6d25304907dc
-- title:
--   Stabilizer Index Volumes: perp span
-- statement:
--   The Stabilizer Index Volumes construction uses the perp span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L179-L188

import Mathlib
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
  {F : Formalism.MainNotions.S.FlagG S r T} {F' : Formalism.MainNotions.S.FlagG S r T'} {L : Matrix (Fin (r + 1)) (Fin (r + 1)) E}

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.perp_span {q : S.V} (hq : ∀ l, S.hT (gg F F' l) q = 0) :
    ∀ y ∈ Submodule.span E (Set.range (gg F F')), S.hT y q = 0 := by sorry
