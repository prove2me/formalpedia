-- Prove2me | Theorems.hex_b1.hex_8d.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_gram_cOf
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.gram_cOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:10:43.698311+00:00
-- url     : https://prove2.me/theorems/b18de3f3-52fd-523f-83c5-9b65c6f6e663
-- title:
--   Stabilizer Index Volumes: gram c Of
-- statement:
--   The Stabilizer Index Volumes construction uses the gram c Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SESymmApply.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SESymmApply.lean#L45-L47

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

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.gram_cOf (g : ι → S.V) (hG : IsUnit (gramOf g).det) (v : S.V) :
    (gramOf g) *ᵥ cOf g v = fun l => S.hT (g l) v := by sorry
