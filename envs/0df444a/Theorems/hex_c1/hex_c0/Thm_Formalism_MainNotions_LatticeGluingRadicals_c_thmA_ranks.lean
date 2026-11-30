-- Prove2me | Theorems.hex_c1.hex_c0.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_thmA_ranks
-- name    : Formalism.MainNotions.LatticeGluingRadicals.c_thmA_ranks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:45:58.914544+00:00
-- url     : https://prove2.me/theorems/c1c0e2a4-cbe1-53c7-8f43-649f0d7b79e0
-- title:
--   Lattice Gluing Radicals: c thm A ranks
-- statement:
--   The Lattice Gluing Radicals construction uses the c thm A ranks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L2840-L2859
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L2840-L2859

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}

theorem Formalism.MainNotions.LatticeGluingRadicals.c_thmA_ranks (hP : IsPair Λ F F' F'' β g) (hU' : HU Λ F F') (hN' : HNd F F')
    (hU'' : HU Λ F F'') (hN'' : HNd F F'') (hPos'' : PosX F'') (hT : T ≠ 0) (k : ℕ)
    (hV : finrank E S.V = k + 2 * r + 1) (h1 : finrank E (Hp Λ F F') = k - 1)
    (h2 : finrank E (Hp Λ F F'') = k - 1) (hk : 1 ≤ k) (hnd : ¬ BNondeg Λ F F' F'' β) :
    finrank E (radL Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) + 1 ∧
      finrank E (radR Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) + 1 := by sorry
