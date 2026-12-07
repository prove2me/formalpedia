-- Prove2me | Theorems.hex_a3.hex_70.Thm_GlobalTheory_TrueGeo_SmallSec_exists_overring
-- name    : GlobalTheory.TrueGeo.SmallSec.exists_overring
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:45:17.36289+00:00
-- url     : https://prove2.me/theorems/a370dc81-d2ac-537c-8188-ec39f6ba00d3
-- title:
--   Small Sec: exists overring
-- statement:
--   The Small Sec construction uses the exists overring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L104-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L104-L121

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.SmallSec.exists_overring (R K : Type) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (h : K) (hint : ¬ IsIntegral R h) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra R S) (_ : Algebra.FiniteType R S)
      (t : S), Function.Injective (algebraMap R S) ∧ t ≠ 0 ∧ Ideal.span {t} ≠ ⊤ ∧
      ∀ a b, algebraMap R K a * h = algebraMap R K b → algebraMap R S a = algebraMap R S b * t := by sorry
