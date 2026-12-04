-- Prove2me | Theorems.hex_d2.hex_2b.Thm_GlobalTheory_HeckeLocN_TLocal_isLocalRing_of_congr
-- name    : GlobalTheory.HeckeLocN.TLocal.isLocalRing_of_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:30:55.382138+00:00
-- url     : https://prove2.me/theorems/d22bd154-bf93-5fc3-bdd0-8b96af667a66
-- title:
--   TLocal: is Local Ring of congr
-- statement:
--   The TLocal construction uses the is Local Ring of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalisationHeckeRingIsLocalRing.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalisationHeckeRingIsLocalRing.lean#L9-L24

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalisationHeckeRingIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
open GlobalTheory GlobalTheory.HeckeLocN GlobalTheory.HeckeLocN.TLocal

theorem GlobalTheory.HeckeLocN.TLocal.isLocalRing_of_congr {O X : Type} [CommRing O] [IsLocalRing O] [Finite X] [Nonempty X] (T : Subalgebra O (X → O))
    (h : ∀ f ∈ T, ∀ x y, f x - f y ∈ IsLocalRing.maximalIdeal O) : IsLocalRing T := by sorry
