-- Prove2me | Theorems.hex_4e.hex_d5.Thm_GlobalTheory_CoverHalf_exists_half
-- name    : GlobalTheory.CoverHalf.exists_half
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:56:47.610684+00:00
-- url     : https://prove2.me/theorems/4ed5af66-8193-5348-bc88-b0893053c770
-- title:
--   Cover Half: exists half
-- statement:
--   The Cover Half construction uses the exists half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHalfOfBasePins.lean#L306-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHalfOfBasePins.lean#L306-L318

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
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
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.CoverHalf.exists_half (Q : Par D) (R : RealDat D A Ks) (pb : Fin 2 → 𝓞 D.host.E) (hH : Q.PinHost) (hl : Q.PinLevel)
    (hO : Oriented Q.l pb) (hP : IsTypePlaces D.host.g pb R.Pg) (hQ : ∀ t, IsTwistPlaces D.host.g (R.Q t))
    (hG : QGuard R) (t : T0) :
    ∃ (pd : ℕ) (l₂ : Level Q.H), IsCoverLevel Q.l pd (coverHalf D (R.Q t)) l₂ ∧
      HalfIs R t Q.l.Mb (coverHalf D (R.Q t)) := by sorry
