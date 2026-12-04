-- Prove2me | Theorems.hex_68.hex_98.Thm_Formalism_L2_SG_Pf_FinXP_conj_triv
-- name    : Formalism.L2.SG.Pf.FinXP.conj_triv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:59:40.582532+00:00
-- url     : https://prove2.me/theorems/68981cd0-bd72-5c08-b33c-2ec291a56815
-- title:
--   Fin XP: conj triv
-- statement:
--   The Fin XP construction uses the conj triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/XLeSpanEXLam.lean#L630-L642
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/XLeSpanEXLam.lean#L630-L642

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.Pf.FinXP.conj_triv {U : Submodule D.host.E (VS D).V} {l φ : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hl : l ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hφ : TrivW U φ) :
    (∀ x ∈ U.map (l : (VS D).V →ₗ[D.host.E] (VS D).V), (l * φ * l⁻¹) x ∈ U.map (l : (VS D).V →ₗ[D.host.E] (VS D).V)) ∧
    ∀ x ∈ orth (VS D) (U.map (l : (VS D).V →ₗ[D.host.E] (VS D).V)),
      (l * φ * l⁻¹) x - x ∈ U.map (l : (VS D).V →ₗ[D.host.E] (VS D).V) := by sorry
