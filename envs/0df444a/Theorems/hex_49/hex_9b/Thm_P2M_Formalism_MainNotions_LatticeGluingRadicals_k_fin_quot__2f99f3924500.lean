-- Prove2me | Theorems.hex_49.hex_9b.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_k_fin_quot__2f99f3924500
-- name    : P2M_Formalism_MainNotions_LatticeGluingRadicals_k_fin_quot__2f99f3924500
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:58.473454+00:00
-- url     : https://prove2.me/theorems/499b82ab-f0be-597b-a7af-bc6231141050
-- title:
--   P2 M Formalism Main Notions Lattice Gluing Radicals k fin quot  2f99f3924500: P2 M Formalism Main Notions Lattice Gluing Radicals k fin quot  2f99f3924500
-- statement:
--   The P2 M Formalism Main Notions Lattice Gluing Radicals k fin quot  2f99f3924500 construction uses the P2 M Formalism Main Notions Lattice Gluing Radicals k fin quot  2f99f3924500 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L8786-L8794
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L8786-L8794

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
variable {T T' : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r (T : E)} {F' F'' : LFlag S r (T' : E)} {β : S.V ≃ₗ[E] S.V}
omit [StarRing E]

theorem P2M_Formalism_MainNotions_LatticeGluingRadicals_k_fin_quot__2f99f3924500 {M X : Type} [AddCommGroup M] [Module (𝓞 E) M] (N : Submodule (𝓞 E) M) [Finite X]
    (f : M → X) (h : ∀ x x', f x = f x' → x - x' ∈ N) : Finite (M ⧸ N) := by sorry

alias «Formalism».«MainNotions».«LatticeGluingRadicals».«k_fin_quot'» := P2M_Formalism_MainNotions_LatticeGluingRadicals_k_fin_quot__2f99f3924500
