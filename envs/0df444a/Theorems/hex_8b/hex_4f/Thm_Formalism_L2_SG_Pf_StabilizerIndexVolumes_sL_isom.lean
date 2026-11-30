-- Prove2me | Theorems.hex_8b.hex_4f.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_isom
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.sL_isom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:21.527002+00:00
-- url     : https://prove2.me/theorems/8b4f92ea-84e2-51a5-aae4-28181a8365c6
-- title:
--   Stabilizer Index Volumes: s L isom
-- statement:
--   The Stabilizer Index Volumes construction uses the s L isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SESymmApply.lean#L121-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SESymmApply.lean#L121-L132

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_8c.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SESymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.sL_isom (g : ι → S.V) (hG : IsUnit (gramOf g).det) (X : Matrix ι ι E)
    (hX : X.conjTranspose * gramOf g * X = gramOf g) (x y : S.V) :
    S.hT (sL g X x) (sL g X y) = S.hT x y := by sorry
