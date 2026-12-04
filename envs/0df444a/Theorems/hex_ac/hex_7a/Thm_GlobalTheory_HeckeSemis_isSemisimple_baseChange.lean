-- Prove2me | Theorems.hex_ac.hex_7a.Thm_GlobalTheory_HeckeSemis_isSemisimple_baseChange
-- name    : GlobalTheory.HeckeSemis.isSemisimple_baseChange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:53:22.899085+00:00
-- url     : https://prove2.me/theorems/ac7a6e29-4d80-5be9-a392-d63f6e7bff8a
-- title:
--   Hecke Semis: is Semisimple base Change
-- statement:
--   The Hecke Semis construction uses the is Semisimple base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorsOnLocalisationSpaceSemisimple.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorsOnLocalisationSpaceSemisimple.lean#L28-L33

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_82.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsSemisimpleOfISupEigenspace
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorsOnLocalisationSpaceSemisimple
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
noncomputable section
open GlobalTheory GlobalTheory.HeckeSemis
open Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem GlobalTheory.HeckeSemis.isSemisimple_baseChange [CharZero K] [FiniteDimensional K V] (f : Module.End K V)
    (hsq : Squarefree (minpoly K f)) (L : Type) [Field L] [Algebra K L] :
    Module.End.IsSemisimple (f.baseChange L) := by sorry
