-- Prove2me | Theorems.hex_6f.hex_b6.Thm_Formalism_L2_SG_Pf_gf_key
-- name    : Formalism.L2.SG.Pf.gf_key
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:00:19.863261+00:00
-- url     : https://prove2.me/theorems/6fb66b83-8eec-507d-addf-00b9340e74a8
-- title:
--   Pf: gf key
-- statement:
--   The Pf construction uses the gf key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/ConcreteLevelAdelicSubset.lean#L1210-L1272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/ConcreteLevelAdelicSubset.lean#L1210-L1272

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.PoincareSetting
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.gf_key : ∃ W : Set I.Ginf, IsOpen W ∧ (1 : I.Ginf) ∈ W ∧
    ∀ γ ∈ I.GFset, γ.1 ∈ W → γ.2 ∈ I.Kset → γ = 1 := by sorry
