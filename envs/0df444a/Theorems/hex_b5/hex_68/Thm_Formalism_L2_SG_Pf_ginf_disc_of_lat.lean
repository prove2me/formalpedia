-- Prove2me | Theorems.hex_b5.hex_68.Thm_Formalism_L2_SG_Pf_ginf_disc_of_lat
-- name    : Formalism.L2.SG.Pf.ginf_disc_of_lat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:00:40.52882+00:00
-- url     : https://prove2.me/theorems/b5686fcf-3d37-5ea9-820b-924d7f7f0b5e
-- title:
--   Pf: ginf disc of lat
-- statement:
--   The Pf construction uses the ginf disc of lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/ConcreteLevelAdelicSubset.lean#L1037-L1093
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/ConcreteLevelAdelicSubset.lean#L1037-L1093

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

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
open NumberField
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.ginf_disc_of_lat (Sg : Subgroup I.Ginf) (s : Finset (Fin I.n → I.E))
    (hspan : Submodule.span I.E (s : Set (Fin I.n → I.E)) = ⊤) (c : ℤ) (hc0 : c ≠ 0)
    (hS : ∀ y ∈ Sg, ∃ M : Matrix (Fin I.n) (Fin I.n) I.E, (∀ v, uMat (y v) = (I.P v)⁻¹ * M.map (I.φ v) * I.P v) ∧
      ∀ l ∈ s, ∀ i, IsIntegral ℤ ((c : I.E) * ((M *ᵥ l) i - l i))) : DiscreteTopology Sg := by sorry
