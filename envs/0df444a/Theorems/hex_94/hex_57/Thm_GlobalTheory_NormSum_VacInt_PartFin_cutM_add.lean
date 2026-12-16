-- Prove2me | Theorems.hex_94.hex_57.Thm_GlobalTheory_NormSum_VacInt_PartFin_cutM_add
-- name    : GlobalTheory.NormSum.VacInt.PartFin.cutM_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:25:11.445467+00:00
-- url     : https://prove2.me/theorems/9457b67d-acdd-5620-8a2b-1a9b8d2f5ec8
-- title:
--   Part Fin: cut M add
-- statement:
--   The Part Fin construction uses the cut M add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPrimeComponentFinsetProd.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPrimeComponentFinsetProd.lean#L33-L43

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_25.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryCharacterTrivialAtNonsplitPlace
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_27.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeIffNonSplitPlaceIdempotent
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCosetIndicatorReadingSphericalOffModulus
import Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPrimeComponentFinsetProd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt GlobalTheory.NormSum.VacInt.PartFin
open GlobalTheory.NormSum.VacInt
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.NormSum.VacInt.PartFin.cutM_add (e e' f : R) (he : e * e = e) (he' : e' * e' = e') (hf : f * f = f) (h0 : e * e' = 0)
    (h : f = e + e') (A : Matrix n n R) : cutM f hf A = cutM e he A * cutM e' he' A := by sorry
