-- Prove2me | Theorems.hex_52.hex_97.Thm_GlobalTheory_OneForm_ratMu_principal_of_whittaker
-- name    : GlobalTheory.OneForm.ratMu_principal_of_whittaker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:12.797596+00:00
-- url     : https://prove2.me/theorems/52973717-1fcb-5591-863b-744920de68f2
-- title:
--   One Form: rat Mu principal of whittaker
-- statement:
--   The One Form construction uses the rat Mu principal of whittaker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L396-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L396-L402

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
open Formalism.BasicNotions Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.OneForm.ratMu_principal_of_whittaker {s : ℕ} (hOk : A.fam.Ok s) (R : RealDat D A Ks) (F : Face D A)
    (hW : GlobalTheory.IndefiniteRowSideFullHecke.CuspidalInducedCharacter.OneWhittakerVector) (hlev : R.grp_levels F) (hind : GoodInduced R)
    (heq : ThetaEquivariant (R.toCx F) (R.gEx F))
    (h2 : (R.toCx F).H2 F.cr false) (h2' : (R.toCx (principalFace F)).H2 (principalFace F).cr false)
    (hr : (R.toCx F).RATmu F.cr false) :
    (R.toCx (principalFace F)).RATmu (principalFace F).cr false := by sorry
