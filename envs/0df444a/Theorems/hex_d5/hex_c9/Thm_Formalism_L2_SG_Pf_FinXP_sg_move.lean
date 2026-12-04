-- Prove2me | Theorems.hex_d5.hex_c9.Thm_Formalism_L2_SG_Pf_FinXP_sg_move
-- name    : Formalism.L2.SG.Pf.FinXP.sg_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:56:43.869407+00:00
-- url     : https://prove2.me/theorems/d5c98684-814d-5bf1-83d6-d05f1ef0ab4a
-- title:
--   Fin XP: sg move
-- statement:
--   The Fin XP construction uses the sg move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/XLeSpanEXLam.lean#L492-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/XLeSpanEXLam.lean#L492-L515

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_9e.hex_9c.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_sg_move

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.Pf.FinXP.sg_move {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {G K : LFlag S r T'} {n : S.V ≃ₗ[E] S.V}
    (hn : n ∈ NLam Λ F) (hX : Xsp K = (Xsp G).map (n : S.V →ₗ[E] S.V)) (hz : K.zt - n G.zt ∈ Xsp K)
    (hLF : IsLift Λ F) (y y' : S.V) (al al' : E) :
    SgRel F K (n y) (n y') al al' ↔ SgRel F G y y' al al' := by sorry
