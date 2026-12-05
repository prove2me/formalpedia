-- Prove2me | Theorems.hex_cd.hex_4f.Thm_GlobalTheory_DerivFaithful_wordProd_cons
-- name    : GlobalTheory.DerivFaithful.wordProd_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:24:03.851919+00:00
-- url     : https://prove2.me/theorems/cd4fa025-13fa-5df0-af71-065d25517c17
-- title:
--   Deriv Faithful: word Prod cons
-- statement:
--   The Deriv Faithful construction uses the word Prod cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulOfDerivationsDualFamily.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulOfDerivationsDualFamily.lean#L18-L19

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]

theorem GlobalTheory.DerivFaithful.wordProd_cons (e : ι → U) (k : ι) (l : List ι) :
    wordProd e (k :: l) = e k * wordProd e l := by sorry
