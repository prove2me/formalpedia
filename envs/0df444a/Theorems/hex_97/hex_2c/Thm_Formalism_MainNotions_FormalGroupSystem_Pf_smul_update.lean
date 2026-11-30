-- Prove2me | Theorems.hex_97.hex_2c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_smul_update
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.smul_update
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:26:31.290712+00:00
-- url     : https://prove2.me/theorems/972cbada-19ec-5a26-9cf9-b0e056472d11
-- title:
--   Pf: smul update
-- statement:
--   The Pf construction uses the smul update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulUpdate.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulUpdate.lean#L54-L62

import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_cd.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulUpdate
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
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.smul_update (C : Level P) (γ : C.Γ) (v : Fin P.nV) (L : P.Tup)
    (A : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) :
    C.smul γ (Function.update (β := fun v => Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) L v A) =
    Function.update (β := fun v => Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) (C.smul γ L) v (A.map (nt_phi (P.W v) (C.act v γ))) := by sorry
