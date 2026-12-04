-- Prove2me | Theorems.hex_59.hex_d4.Thm_GlobalTheory_RatCls_hform_inclR
-- name    : GlobalTheory.RatCls.hform_inclR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:01:16.793722+00:00
-- url     : https://prove2.me/theorems/59d498aa-19f0-503a-9f14-7364fd882fe3
-- title:
--   Rat Cls: hform incl R
-- statement:
--   The Rat Cls construction uses the hform incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNormClassOfRationalIsometryTraceForm.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNormClassOfRationalIsometryTraceForm.lean#L76-L79

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormClassOfRationalIsometryTraceForm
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
noncomputable section
open GlobalTheory GlobalTheory.RatCls
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} (P : PPol σ n)

theorem GlobalTheory.RatCls.hform_inclR (J : Matrix (Fin n) (Fin n) E) (a b : Fin n → E) :
    Formalism.UG.hform (sigR F σ) (JR F J) (fun i => inclR F (a i)) (fun i => inclR F (b i)) =
      inclR F (Formalism.UG.hform (σ : E →+* E) J a b) := by sorry
