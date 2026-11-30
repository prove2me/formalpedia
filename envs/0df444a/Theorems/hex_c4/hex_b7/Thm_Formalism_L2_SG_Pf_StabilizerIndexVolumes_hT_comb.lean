-- Prove2me | Theorems.hex_c4.hex_b7.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_hT_comb
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.hT_comb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:27.653829+00:00
-- url     : https://prove2.me/theorems/c4b77e57-58a1-434d-aa66-6f48b2402080
-- title:
--   Stabilizer Index Volumes: h T comb
-- statement:
--   The Stabilizer Index Volumes construction uses the h T comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SESymmApply.lean#L93-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SESymmApply.lean#L93-L119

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

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.hT_comb (g : ι → S.V) (hG : IsUnit (gramOf g).det) (x y : S.V) (α β : ι → E) :
    S.hT (x + ∑ m, α m • g m) (y + ∑ n, β n • g n) =
      S.hT x y + star (cOf g x) ⬝ᵥ ((gramOf g) *ᵥ β) + star α ⬝ᵥ ((gramOf g) *ᵥ cOf g y) +
        star α ⬝ᵥ ((gramOf g) *ᵥ β) := by sorry
