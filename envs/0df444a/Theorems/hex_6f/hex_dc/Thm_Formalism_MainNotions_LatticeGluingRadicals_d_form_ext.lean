-- Prove2me | Theorems.hex_6f.hex_dc.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_form_ext
-- name    : Formalism.MainNotions.LatticeGluingRadicals.d_form_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:11:58.907963+00:00
-- url     : https://prove2.me/theorems/6fdce857-19cc-50d9-924a-b624a92c9ee2
-- title:
--   Lattice Gluing Radicals: d form ext
-- statement:
--   The Lattice Gluing Radicals construction uses the d form ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L2932-L2948
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L2932-L2948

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

theorem Formalism.MainNotions.LatticeGluingRadicals.d_form_ext (A B C Dd ε : ℂ) (T T' : ℝ) (hε : ε.im ≠ 0)
    (h10 : T * ‖A * 1 + B * 0‖ ^ 2 - T' * ‖C * 1 + Dd * 0‖ ^ 2 = T * ‖(1 : ℂ)‖ ^ 2 - T' * ‖(0 : ℂ)‖ ^ 2)
    (h01 : T * ‖A * 0 + B * 1‖ ^ 2 - T' * ‖C * 0 + Dd * 1‖ ^ 2 = T * ‖(0 : ℂ)‖ ^ 2 - T' * ‖(1 : ℂ)‖ ^ 2)
    (h11 : T * ‖A * 1 + B * 1‖ ^ 2 - T' * ‖C * 1 + Dd * 1‖ ^ 2 = T * ‖(1 : ℂ)‖ ^ 2 - T' * ‖(1 : ℂ)‖ ^ 2)
    (hε1 : T * ‖A * ε + B * 1‖ ^ 2 - T' * ‖C * ε + Dd * 1‖ ^ 2 = T * ‖ε‖ ^ 2 - T' * ‖(1 : ℂ)‖ ^ 2)
    (u v : ℂ) :
    T * ‖A * u + B * v‖ ^ 2 - T' * ‖C * u + Dd * v‖ ^ 2 = T * ‖u‖ ^ 2 - T' * ‖v‖ ^ 2 := by sorry
