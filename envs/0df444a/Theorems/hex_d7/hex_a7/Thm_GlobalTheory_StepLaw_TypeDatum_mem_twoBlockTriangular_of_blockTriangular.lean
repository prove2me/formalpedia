-- Prove2me | Theorems.hex_d7.hex_a7.Thm_GlobalTheory_StepLaw_TypeDatum_mem_twoBlockTriangular_of_blockTriangular
-- name    : GlobalTheory.StepLaw.TypeDatum.mem_twoBlockTriangular_of_blockTriangular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:57:43.842154+00:00
-- url     : https://prove2.me/theorems/d7a7db71-b5fd-5897-8ed5-980d7fea3879
-- title:
--   Type Datum: mem two Block Triangular of block Triangular
-- statement:
--   The Type Datum construction uses the mem two Block Triangular of block Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypePlacesLocalDatumBlockTriangularLaw.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypePlacesLocalDatumBlockTriangularLaw.lean#L28-L40

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepLaw GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {a b r t j : ℕ}

theorem GlobalTheory.StepLaw.TypeDatum.mem_twoBlockTriangular_of_blockTriangular (ea : a = r + j * t) (eb : b = r + (j + 1) * t) {g : GL (Fin b) κ}
    (hg : g ∈ blockTri (blkOf r t)) : g ∈ blockTri (blk2 a) := by sorry
