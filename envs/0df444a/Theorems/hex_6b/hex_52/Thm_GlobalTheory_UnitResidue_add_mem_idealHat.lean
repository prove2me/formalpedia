-- Prove2me | Theorems.hex_6b.hex_52.Thm_GlobalTheory_UnitResidue_add_mem_idealHat
-- name    : GlobalTheory.UnitResidue.add_mem_idealHat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:17:41.734155+00:00
-- url     : https://prove2.me/theorems/6b527c82-600d-58cd-9efc-ba50669d3eb6
-- title:
--   Unit Residue: add mem ideal Hat
-- statement:
--   The Unit Residue construction uses the add mem ideal Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L89-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L89-L106

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitResidue
open GlobalTheory.AdLat GlobalTheory.AdLat.RootNear

theorem GlobalTheory.UnitResidue.add_mem_idealHat (D : D7) (I : Ideal (𝓞 D.host.E)) (N : ℕ) (hN : (N : 𝓞 D.host.E) ∈ I)
    (b u : 𝓞 D.host.E) (hb : b - u ∈ I) (w : Af D.host.F ⊗[D.host.F] D.host.E) (hw : w ∈ intAE D)
    (h1 : (1 : Af D.host.F ⊗[D.host.F] D.host.E) ∈ intAE D) :
    (1 : Af D.host.F) ⊗ₜ[D.host.F] (b : D.host.E) + (N : Af D.host.F ⊗[D.host.F] D.host.E) * w -
      (1 : Af D.host.F) ⊗ₜ[D.host.F] (u : D.host.E) ∈ GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions.idealHat D I := by sorry
