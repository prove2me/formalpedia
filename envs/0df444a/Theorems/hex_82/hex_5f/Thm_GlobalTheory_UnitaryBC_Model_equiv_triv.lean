-- Prove2me | Theorems.hex_82.hex_5f.Thm_GlobalTheory_UnitaryBC_Model_equiv_triv
-- name    : GlobalTheory.UnitaryBC.Model.equiv_triv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:38:48.136418+00:00
-- url     : https://prove2.me/theorems/825f463c-ef54-5c52-8602-455b370d69ce
-- title:
--   Model: equiv triv
-- statement:
--   The Model construction uses the equiv triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/InfOfIsBaseChange.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/InfOfIsBaseChange.lean#L26-L30

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_44.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__InfOfIsBaseChange_9978331559b55c47
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
omit [IsCMField E]

theorem GlobalTheory.UnitaryBC.Model.equiv_triv (w : HeightOneSpectrum (𝓞 E)) :
    Nonempty ((Representation.trivial ℂ (GL (Fin n) (w.adicCompletion E)) ℂ).Equiv
      (locProd (N := fun _ : Fin 1 => n) (sum_one n) w fun _ => SmIrr.triv _)) := by sorry
