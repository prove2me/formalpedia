-- Prove2me | Theorems.hex_b5.hex_5e.Thm_GlobalTheory_TrEll_BaseChg_tmul_eq_smul
-- name    : GlobalTheory.TrEll.BaseChg.tmul_eq_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:42:08.309879+00:00
-- url     : https://prove2.me/theorems/b55e0b9e-5dfe-5e0d-b691-ef3ae2257a33
-- title:
--   Base Chg: tmul eq smul
-- statement:
--   The Base Chg construction uses the tmul eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianIsometryBaseChange.lean#L185-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianIsometryBaseChange.lean#L185-L188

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
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
variable {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') {n : ℕ}

theorem GlobalTheory.TrEll.BaseChg.tmul_eq_smul (a : k') (l : Fld P) :
    (a ⊗ₜ[F] l : k' ⊗[F] Fld P) = ((a ⊗ₜ[F] (1 : E) : k' ⊗[F] E)) • ((1 : k') ⊗ₜ[F] l) := by sorry
