-- Prove2me | Theorems.hex_b2.hex_04.Thm_GlobalTheory_WeilDeligne_InertiaSplit_eq_algebraMap_of_charpoly
-- name    : GlobalTheory.WeilDeligne.InertiaSplit.eq_algebraMap_of_charpoly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:59.414742+00:00
-- url     : https://prove2.me/theorems/b2046068-09b3-5b61-a7ff-1b325b1176c0
-- title:
--   Inertia Split: eq algebra Map of charpoly
-- statement:
--   The Inertia Split construction uses the eq algebra Map of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqAlgebraMapOfCharpoly.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqAlgebraMapOfCharpoly.lean#L47-L54

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_60.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqAlgebraMapOfCharpoly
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.InertiaSplit
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.WeilDeligne.InertiaSplit.eq_algebraMap_of_charpoly {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {x : Module.End ℂ V} (hs : x.IsSemisimple) {z : ℂ}
    (hc : x.charpoly = (X - C z) ^ finrank ℂ V) : x = algebraMap ℂ (Module.End ℂ V) z := by sorry
