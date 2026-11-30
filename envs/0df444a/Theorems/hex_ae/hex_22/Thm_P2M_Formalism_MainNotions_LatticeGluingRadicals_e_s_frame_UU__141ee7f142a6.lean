-- Prove2me | Theorems.hex_ae.hex_22.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_e_s_frame_UU__141ee7f142a6
-- name    : P2M_Formalism_MainNotions_LatticeGluingRadicals_e_s_frame_UU__141ee7f142a6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:57.304375+00:00
-- url     : https://prove2.me/theorems/ae22cd59-aae6-5b41-bf45-6348fe4baaa7
-- title:
--   P2 M Formalism Main Notions Lattice Gluing Radicals e s frame UU  141ee7f142a6: P2 M Formalism Main Notions Lattice Gluing Radicals e s frame UU  141ee7f142a6
-- statement:
--   The P2 M Formalism Main Notions Lattice Gluing Radicals e s frame UU  141ee7f142a6 construction uses the P2 M Formalism Main Notions Lattice Gluing Radicals e s frame UU  141ee7f142a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L4603-L4614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L4603-L4614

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {g : ℕ}

theorem P2M_Formalism_MainNotions_LatticeGluingRadicals_e_s_frame_UU__141ee7f142a6 (hz' : IsLift Λ F') {s : 𝓞 E} (h : ∀ a, s • frame F' a ∈ Λ) (a : Fin (r + 1)) :
    s • frame F' a ∈ UU Λ F F' := by sorry

alias «Formalism».«MainNotions».«LatticeGluingRadicals».«e_s_frame_UU'» := P2M_Formalism_MainNotions_LatticeGluingRadicals_e_s_frame_UU__141ee7f142a6
