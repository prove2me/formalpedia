-- Prove2me | Theorems.hex_b9.hex_9a.Thm_GlobalTheory_CompanionTheory_LTPer_exact_degrees_of_product
-- name    : GlobalTheory.CompanionTheory.LTPer.exact_degrees_of_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:47:08.492236+00:00
-- url     : https://prove2.me/theorems/b99a42f6-fec6-567b-9f90-abaa9dc055cf
-- title:
--   LTPer: exact degrees of product
-- statement:
--   The LTPer construction uses the exact degrees of product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTatePeriodNotFiltered.lean#L16-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTatePeriodNotFiltered.lean#L16-L63

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_d1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisActionPeriodProductStatement
import Definitions.hex_ab.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodProductFiltrationLevelsStatement
import Definitions.hex_ce.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeTateCharacterWeightStatement
import Definitions.hex_98.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SenUnramifiedCharacterPeriodStatement
import Definitions.hex_c9.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SenPeriodFiniteExtensionStatement
import Definitions.hex_d3.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTatePeriodNotFiltered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer

theorem GlobalTheory.CompanionTheory.LTPer.exact_degrees_of_product : ∀ {l : ℕ} [Fact l.Prime] (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ),
    (∀ (g : GQ l) (hg : g ∈ GK K), (∀ u ∈ GroundTheory.PAdicHodge.unramifiedClosure l, g u = u) →
      Algebra.norm ℚ_[l] ((χ ⟨g, hg⟩ : (↥K.1)ˣ) : ↥K.1) =
        (((GroundTheory.PAdicHodge.cycloChar ⊥ (Formalism.Per6.toBot g) : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l])) →
    ∀ t : (↥K.1 →ₐ[ℚ_[l]] Om l) → Formalism.Per6.BdRp l, (∀ μ, PrePer K χ μ (t μ)) →
      ∀ μ, (μ = K.1.val → t μ ∉ FB l 2) ∧ (μ ≠ K.1.val → t μ ∉ FB l 1) := by sorry
