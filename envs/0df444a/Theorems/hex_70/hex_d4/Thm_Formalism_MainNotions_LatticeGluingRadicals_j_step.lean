-- Prove2me | Theorems.hex_70.hex_d4.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_step
-- name    : Formalism.MainNotions.LatticeGluingRadicals.j_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:13:09.925274+00:00
-- url     : https://prove2.me/theorems/70d4c6e7-19a8-5e96-9070-375cdbd7f135
-- title:
--   Lattice Gluing Radicals: j step
-- statement:
--   The Lattice Gluing Radicals construction uses the j step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L6945-L6962
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L6945-L6962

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
open NumberField Module
variable {E : Type} [Field E] [NumberField E] {e : ℕ}

theorem Formalism.MainNotions.LatticeGluingRadicals.j_step {L D : Submodule (𝓞 E) (Fin e → E)} (hL : j_Lat L) (hD : j_Lat D)
    (A : (Fin e → E) ≃ₗ[E] (Fin e → E)) (g : ℕ) (hg : 0 < g)
    (h : ∀ y ∈ L, ∃ d ∈ D, A y = (g : E) • d) :
    (g : ℚ) ^ (e * finrank ℚ E) * j_del D ≤
      |Algebra.norm ℚ (LinearMap.det (A : (Fin e → E) →ₗ[E] (Fin e → E)))| * j_del L := by sorry
