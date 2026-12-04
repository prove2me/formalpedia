-- Prove2me | Theorems.hex_73.hex_97.Thm_GlobalTheory_T_localisation_heckeRing_isLocalRing
-- name    : GlobalTheory.T.localisation_heckeRing_isLocalRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:52:45.483481+00:00
-- url     : https://prove2.me/theorems/73972e59-687a-5eca-a246-cfc88f09f535
-- title:
--   T: localisation hecke Ring is Local Ring
-- statement:
--   The T construction uses the localisation hecke Ring is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalisationHeckeRingIsLocalRingStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalisationHeckeRingIsLocalRingStatement.lean#L8-L9

import Mathlib
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalisationHeckeRingIsLocalRing
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_24.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalisationHeckeRingIsLocalRingStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localisation_heckeRing_isLocalRing : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂) (hs : HeckeStd0 B) (hd : FinDimV B) (i : LocT B), IsLocalRing (TOf B i) := by sorry
