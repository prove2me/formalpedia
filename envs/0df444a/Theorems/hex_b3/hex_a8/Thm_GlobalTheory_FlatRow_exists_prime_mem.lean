-- Prove2me | Theorems.hex_b3.hex_a8.Thm_GlobalTheory_FlatRow_exists_prime_mem
-- name    : GlobalTheory.FlatRow.exists_prime_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:38:25.95033+00:00
-- url     : https://prove2.me/theorems/b3a8ea6b-3c64-5dd5-b52a-ec0ddabaa39d
-- title:
--   Flat Row: exists prime mem
-- statement:
--   The Flat Row construction uses the exists prime mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FlatSectionAndDegree.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FlatSectionAndDegree.lean#L85-L92

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormSquareExists
import Definitions.hex_e0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisBaseChangeLocalAlgebraStatement
import Definitions.hex_c6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisLocalizationAtPrimeStatement
import Definitions.hex_2b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisOfLocalizationsAtPrimeStatement
import Definitions.hex_ac.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactificationOpenOfClosed
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_2d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemiabelianActionPullbackWeight
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSectionAndDegree
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.FlatRow
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {U : (Xo.XF c).Opens} {τ : E →+* ℂ}

theorem GlobalTheory.FlatRow.exists_prime_mem {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 K) ∈ w.asIdeal := by sorry
