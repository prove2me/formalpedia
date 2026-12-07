-- Prove2me | Theorems.hex_5a.hex_d8.Thm_GlobalTheory_CompanionTheory_TorusAverage_admissible_twisted_local_data
-- name    : GlobalTheory.CompanionTheory.TorusAverage.admissible_twisted_local_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:33:36.570577+00:00
-- url     : https://prove2.me/theorems/5ad86587-edd6-5b2b-8c92-5186714d71e2
-- title:
--   Torus Average: admissible twisted local data
-- statement:
--   The Torus Average construction uses the admissible twisted local data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusAverageIdentity.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusAverageIdentity.lean#L53-L63

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_7d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusAverageIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusAverage
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.TorusAverage.admissible_twisted_local_data {c : HeckeCharacter K} {M : ∀ v : Pl, LM c v} (hM : AdmM M) (Sv : Finset Pl)
    (m : Pl →₀ ℤ) (u : ∀ v : Sv, (Qv v.1)ˣ) : AdmM (twM M Sv m u) := by sorry
