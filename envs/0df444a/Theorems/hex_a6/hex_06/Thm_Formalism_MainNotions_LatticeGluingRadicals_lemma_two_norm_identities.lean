-- Prove2me | Theorems.hex_a6.hex_06.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_norm_identities
-- name    : Formalism.MainNotions.LatticeGluingRadicals.lemma_two_norm_identities
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:12:59.218315+00:00
-- url     : https://prove2.me/theorems/a606aefe-54e4-5db9-b1df-2c4400c427b0
-- title:
--   Lattice Gluing Radicals: lemma two norm identities
-- statement:
--   The Lattice Gluing Radicals construction uses the lemma two norm identities property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L1216-L1239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L1216-L1239

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.LatticeGluingRadicals.lemma_two_norm_identities (D : D7) (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u))
    (F' : VanishingOnXAndXPlusGluing.FlS D T') (hF : FixedHyp D Λ F) (hPr : PrimeHyp D u T') (hT : IsTerm Λ (gS D) F F') :
    (∀ τ : D.host.E →+* ℂ, ∀ y ∈ Ylift Λ F F', ∀ y' ∈ Ylift' Λ F F', ∀ al al' : D.host.E,
      SgRel F F' y y' al al' →
        nrm (hS D) τ y - nrm (hS D) τ y' =
          ((Tu D u : ℕ) : ℝ) * ‖τ al‖ ^ 2 - (T' : ℝ) * ‖τ al'‖ ^ 2) ∧
    (∀ τ : D.host.E →+* ℂ, ∀ y ∈ Ylift Λ F F', ∀ y' ∈ Xsp F', ∀ al al' : D.host.E,
      SgRel F F' y y' al al' →
        ((Tu D u : ℕ) : ℝ) * ‖τ al‖ ^ 2 = chSh (Tu D u) T' F F' τ ^ 2 * nrm (hS D) τ y ∧
        (T' : ℝ) * ‖τ al'‖ ^ 2 = invSh (Tu D u) T' F F' τ ^ 2 * nrm (hS D) τ y) ∧
    (∀ τ : D.host.E →+* ℂ, ∀ y ∈ Xsp F, ∀ y' ∈ Ylift' Λ F F', ∀ al al' : D.host.E,
      SgRel F F' y y' al al' →
        ((Tu D u : ℕ) : ℝ) * ‖τ al‖ ^ 2 = invSh (Tu D u) T' F F' τ ^ 2 * nrm (hS D) τ y' ∧
        (T' : ℝ) * ‖τ al'‖ ^ 2 = chSh (Tu D u) T' F F' τ ^ 2 * nrm (hS D) τ y') := by sorry
