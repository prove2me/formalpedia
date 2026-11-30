-- Prove2me | Theorems.hex_7c.hex_d1.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_d_comp_frame__700214b796d1
-- name    : P2M_Formalism_MainNotions_LatticeGluingRadicals_d_comp_frame__700214b796d1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:03:00.598993+00:00
-- url     : https://prove2.me/theorems/7cd1c243-6eb5-5e0c-b3a6-06407e6d99fb
-- title:
--   P2 M Formalism Main Notions Lattice Gluing Radicals d comp frame  700214b796d1: P2 M Formalism Main Notions Lattice Gluing Radicals d comp frame  700214b796d1
-- statement:
--   The P2 M Formalism Main Notions Lattice Gluing Radicals d comp frame  700214b796d1 construction uses the P2 M Formalism Main Notions Lattice Gluing Radicals d comp frame  700214b796d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L3589-L3595
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L3589-L3595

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}

theorem P2M_Formalism_MainNotions_LatticeGluingRadicals_d_comp_frame__700214b796d1 (b : Fin (r + 1)) :
    d_Comp F F' (frame F' b) 0 (if b = Fin.last r then 1 else 0) := by sorry

alias «Formalism».«MainNotions».«LatticeGluingRadicals».«d_comp_frame'» := P2M_Formalism_MainNotions_LatticeGluingRadicals_d_comp_frame__700214b796d1
