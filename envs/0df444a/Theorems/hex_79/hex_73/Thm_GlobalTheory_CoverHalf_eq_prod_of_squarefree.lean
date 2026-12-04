-- Prove2me | Theorems.hex_79.hex_73.Thm_GlobalTheory_CoverHalf_eq_prod_of_squarefree
-- name    : GlobalTheory.CoverHalf.eq_prod_of_squarefree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:56:28.151938+00:00
-- url     : https://prove2.me/theorems/7973043f-9b0c-5208-b00f-749ef29296de
-- title:
--   Cover Half: eq prod of squarefree
-- statement:
--   The Cover Half construction uses the eq prod of squarefree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHalfOfBasePins.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHalfOfBasePins.lean#L16-L32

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

theorem GlobalTheory.CoverHalf.eq_prod_of_squarefree {S : Type} [CommRing S] [IsDedekindDomain S] {I : Ideal S} (hI : Squarefree I)
    (P : Finset (HeightOneSpectrum S)) (hP : ∀ v, v ∈ P ↔ I ≤ v.asIdeal) : I = ∏ v ∈ P, v.asIdeal := by sorry
