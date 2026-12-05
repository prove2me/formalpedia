-- Prove2me | Theorems.hex_6b.hex_83.Thm_GlobalTheory_StepLaw_TypeDatum_diagonalBlock_restrictTopBlock
-- name    : GlobalTheory.StepLaw.TypeDatum.diagonalBlock_restrictTopBlock
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:20:35.007106+00:00
-- url     : https://prove2.me/theorems/6b83c74c-ba26-58e6-a547-dc6a4e3db5fa
-- title:
--   Type Datum: diagonal Block restrict Top Block
-- statement:
--   The Type Datum construction uses the diagonal Block restrict Top Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypePlacesLocalDatumBlockTriangularLaw.lean#L55-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypePlacesLocalDatumBlockTriangularLaw.lean#L55-L72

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

theorem GlobalTheory.StepLaw.TypeDatum.diagonalBlock_restrictTopBlock (hab : a ≤ b) (ea : a = r + j * t) (eb : b = r + (j + 1) * t) {g : GL (Fin b) κ}
    (hg : g ∈ blockTri (blkOf r t)) {c : ℕ} (hc : c ≤ j) :
    dBlk (blkOf r t) c (upperLeftBlock hab g) = dBlk (blkOf r t) c g := by sorry
