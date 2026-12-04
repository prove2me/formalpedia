-- Prove2me | Theorems.hex_9f.hex_d4.Thm_GlobalTheory_CoverHalf_coverHalf_spec
-- name    : GlobalTheory.CoverHalf.coverHalf_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:06:52.920269+00:00
-- url     : https://prove2.me/theorems/9fd474c9-9303-5bf1-a146-b05490510c37
-- title:
--   Cover Half: cover Half spec
-- statement:
--   The Cover Half construction uses the cover Half spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHalfOfBasePins.lean#L174-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHalfOfBasePins.lean#L174-L244

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.FWT Formalism.L2.Pj Formalism.L2.Pj.LPb ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open GlobalTheory GlobalTheory.CoverHalf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.CoverHalf.coverHalf_spec {Q : Finset (Pl D.host.E)} (hQ : IsTwistPlaces D.host.g Q)
    (h2 : ∀ PP ∈ Q, (2 : 𝓞 D.host.E) ∉ PP.asIdeal)
    (h1 : ∀ PP ∈ Q, ∀ PP' ∈ Q, (∃ p : ℕ, p.Prime ∧ (p : 𝓞 D.host.E) ∈ PP.asIdeal ∧ (p : 𝓞 D.host.E) ∈ PP'.asIdeal) →
      PP.asIdeal.comap (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) = PP'.asIdeal.comap (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))) :
    ∃ pd : ℕ, Odd pd ∧ Nat.Coprime pd (D.host.g 0 * D.host.g 1) ∧
      (∃ G : Set (𝓞 D.host.E), coverHalf D Q = Ideal.span G ∧ G ⊆ Algebra.adjoin ℤ {w0E D}) ∧
      coverHalf D Q * (coverHalf D Q).map (bH D) = Ideal.span {(pd : 𝓞 D.host.E)} ∧
      coverHalf D Q ⊔ (coverHalf D Q).map (bH D) = ⊤ := by sorry
