-- Prove2me | Theorems.hex_b8.hex_40.Thm_GlobalTheory_TrueGeo_SmallSec_exists_emb
-- name    : GlobalTheory.TrueGeo.SmallSec.exists_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:45:23.725404+00:00
-- url     : https://prove2.me/theorems/b8406287-ebcf-50d5-a140-d8cb2482d92d
-- title:
--   Small Sec: exists emb
-- statement:
--   The Small Sec construction uses the exists emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L27-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L27-L55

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

theorem GlobalTheory.TrueGeo.SmallSec.exists_emb (K : Type) [Field K] [Algebra F K] [Module.Finite F K] (O : ValuationSubring K)
    (v : HeightOneSpectrum (𝓞 F)) (e : Ext v)
    (h : ∀ x : 𝓞 F, O.valuation (algebraMap F K (x : F)) < 1 ↔ x ∈ v.asIdeal) :
    ∃ ψ : K →ₐ[F] AlgebraicClosure F, (∀ x ∈ O, e.w (ψ x) ≤ 1) ∧
      ∀ x, O.valuation x < 1 → e.w (ψ x) < 1 := by sorry
