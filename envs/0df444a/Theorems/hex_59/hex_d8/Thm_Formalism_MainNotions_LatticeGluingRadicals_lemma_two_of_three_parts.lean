-- Prove2me | Theorems.hex_59.hex_d8.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_two_of_three_parts
-- name    : Formalism.MainNotions.LatticeGluingRadicals.lemma_two_of_three_parts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:12:59.201544+00:00
-- url     : https://prove2.me/theorems/59d83cd0-b163-5796-81a6-6a7269e84a56
-- title:
--   Lattice Gluing Radicals: lemma two of three parts
-- statement:
--   The Lattice Gluing Radicals construction uses the lemma two of three parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L1241-L1250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L1241-L1250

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

theorem Formalism.MainNotions.LatticeGluingRadicals.lemma_two_of_three_parts (D : D7) (u : D.what₂.Word) (T' : ℕ) (Λ : VanishingOnXAndXPlusGluing.LatS D) (F : VanishingOnXAndXPlusGluing.FlS D (Tu D u))
    (F' : VanishingOnXAndXPlusGluing.FlS D T') (hF : FixedHyp D Λ F) (hPr : PrimeHyp D u T') (hT : IsTerm Λ (gS D) F F')
    (h1 : ∀ y ∈ Ylift Λ F F', ∀ y' ∈ Ylift' Λ F F',
      ∃! p : D.host.E × D.host.E, SgRel F F' y y' p.1 p.2)
    (h2 : ∀ y₁ ∈ Ylift Λ F F', ∀ y₂ ∈ Ylift Λ F F', ∀ y₁' ∈ Ylift' Λ F F', ∀ y₂' ∈ Ylift' Λ F F',
      ∀ al al' : D.host.E, SgRel F F' y₁ y₁' al al' → SgRel F F' y₂ y₂' al al' →
        y₁ - y₂ ∈ Xsp F ∧ y₁' - y₂' ∈ Xsp F')
    (h3 : ∀ al al' : D.host.E, ∃ y ∈ Ylift Λ F F', ∃ y' ∈ Ylift' Λ F F', SgRel F F' y y' al al') :
    VanishingOnXAndXPlusGluing.Lem2 D Λ (Tu D u) T' F F' := by sorry
