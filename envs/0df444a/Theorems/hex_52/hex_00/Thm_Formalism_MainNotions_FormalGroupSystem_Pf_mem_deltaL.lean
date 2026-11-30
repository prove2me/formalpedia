-- Prove2me | Theorems.hex_52.hex_00.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_deltaL
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.mem_deltaL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:27:09.928995+00:00
-- url     : https://prove2.me/theorems/520073b6-e8db-5e43-89d8-07a92f5b5144
-- title:
--   Pf: mem delta L
-- statement:
--   The Pf construction uses the mem delta L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GShiftRowGenMonomial.lean#L318-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GShiftRowGenMonomial.lean#L318-L325

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.FormalGroupSystem.Pf.mem_deltaL {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {k : ℕ} {ν : Fin k → ℕ}
    {g : Matrix (Fin k) (Fin k) Kf} {F : MvPolynomial (Fin k × Fin k) Kf} :
    F ∈ deltaL O Kf k ν g ↔ ∃ f ∈ weyl O k k le_rfl ν, map (algebraMap O Kf) f = rowAct Kf g F := by sorry
