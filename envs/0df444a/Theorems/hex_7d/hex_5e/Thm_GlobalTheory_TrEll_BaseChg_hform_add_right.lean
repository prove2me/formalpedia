-- Prove2me | Theorems.hex_7d.hex_5e.Thm_GlobalTheory_TrEll_BaseChg_hform_add_right
-- name    : GlobalTheory.TrEll.BaseChg.hform_add_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:44:20.082073+00:00
-- url     : https://prove2.me/theorems/7d5eab2a-cec4-518e-bdfb-a9305123d7af
-- title:
--   Base Chg: hform add right
-- statement:
--   The Base Chg construction uses the hform add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianIsometryBaseChange.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianIsometryBaseChange.lean#L39-L41

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.BaseChg
variable {F : Type} [Field F] {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k']
  (ψ : k →ₐ[F] k')
variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] (s : A →+* A) (G : Matrix ι ι A)

theorem GlobalTheory.TrEll.BaseChg.hform_add_right (u v v' : ι → A) :
    Formalism.UG.hform s G u (v + v') = Formalism.UG.hform s G u v + Formalism.UG.hform s G u v' := by sorry
