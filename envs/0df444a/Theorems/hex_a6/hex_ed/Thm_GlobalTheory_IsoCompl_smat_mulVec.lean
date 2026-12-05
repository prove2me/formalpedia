-- Prove2me | Theorems.hex_a6.hex_ed.Thm_GlobalTheory_IsoCompl_smat_mulVec
-- name    : GlobalTheory.IsoCompl.smat_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:48:03.059348+00:00
-- url     : https://prove2.me/theorems/a6edaf5c-789b-5517-aaca-cfda5f612189
-- title:
--   Iso Compl: smat mul Vec
-- statement:
--   The Iso Compl construction uses the smat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L61-L71

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
variable {E R : Type} [Field E] [CommRing R] {k w v a b : ℕ}

theorem GlobalTheory.IsoCompl.smat_mulVec (ι : E →+* R) (B : Fin k → Matrix (Fin w) (Fin v) E) (P : Matrix (Fin w) (Fin a) E)
    (Q : Matrix (Fin b) (Fin v) E) (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R) (p : Fin w) (q : Fin v) :
    ((smat B P Q).map ι *ᵥ Sum.elim z (fun rs => y rs.1 rs.2)) (p, q) =
      (∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι) p q := by sorry
