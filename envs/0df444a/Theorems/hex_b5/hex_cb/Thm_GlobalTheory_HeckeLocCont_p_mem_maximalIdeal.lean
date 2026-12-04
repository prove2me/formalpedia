-- Prove2me | Theorems.hex_b5.hex_cb.Thm_GlobalTheory_HeckeLocCont_p_mem_maximalIdeal
-- name    : GlobalTheory.HeckeLocCont.p_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:30:39.646486+00:00
-- url     : https://prove2.me/theorems/b5cb5b5b-23fc-5ac4-a969-877f0b0c6cf5
-- title:
--   Hecke Loc Cont: p mem maximal Ideal
-- statement:
--   The Hecke Loc Cont construction uses the p mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalisationGaloisCharacterContinuous.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalisationGaloisCharacterContinuous.lean#L33-L38

import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_01.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalisationGaloisCharacterContinuous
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
open GlobalTheory GlobalTheory.HeckeLocCont
open IsLocalRing

theorem GlobalTheory.HeckeLocCont.p_mem_maximalIdeal {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsLocalRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] : ((p : ℕ) : O) ∈ maximalIdeal O := by sorry
