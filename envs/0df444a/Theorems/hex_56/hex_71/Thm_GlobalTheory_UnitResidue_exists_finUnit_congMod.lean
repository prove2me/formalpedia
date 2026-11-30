-- Prove2me | Theorems.hex_56.hex_71.Thm_GlobalTheory_UnitResidue_exists_finUnit_congMod
-- name    : GlobalTheory.UnitResidue.exists_finUnit_congMod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:17:54.406608+00:00
-- url     : https://prove2.me/theorems/5671f8ed-96ed-5ba2-a5bd-5b60bf88de9f
-- title:
--   Unit Residue: exists fin Unit cong Mod
-- statement:
--   The Unit Residue construction uses the exists fin Unit cong Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L108-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitChineseRemainder.lean#L108-L132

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

theorem GlobalTheory.UnitResidue.exists_finUnit_congMod : ∀ (D : D7) (I J : Ideal (𝓞 D.host.E)), I ≠ ⊥ → J ≠ ⊥ → I ⊔ J = ⊤ → ∀ u : 𝓞 D.host.E, IsUnit (Ideal.Quotient.mk I u) → ∃ x : (AE D)ˣ, FinUnit x ∧ GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions.CongMod I x u ∧ GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions.CongMod J x 1 := by sorry
