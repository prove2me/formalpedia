-- Prove2me | Theorems.hex_a7.hex_3d.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_rank1
-- name    : Formalism.MainNotions.LatticeGluingRadicals.k_rank1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:13:04.995259+00:00
-- url     : https://prove2.me/theorems/a73db176-119d-5d76-9338-ddb3b8aacb45
-- title:
--   Lattice Gluing Radicals: k rank1
-- statement:
--   The Lattice Gluing Radicals construction uses the k rank1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L8587-L8708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L8587-L8708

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem Formalism.MainNotions.LatticeGluingRadicals.k_rank1 (hc : StarConj E) (a : S.V →ₗ[E] E) {l : Submodule E S.V} (hnd : l ⊓ orth S l = ⊥)
    (hinj : ∀ x ∈ l, a x = 0 → x = 0) (hne : l ≠ ⊥) {L : Submodule (𝓞 E) S.V} (hfg : L.FG)
    (hspan : spanE S L = l) (κ : (E →+* ℂ) → ℝ) (hκ : ∀ τ, 0 < κ τ) (Tr : ℝ) (hT : 0 < Tr)
    (harch : ∀ x ∈ l, ∀ τ : E →+* ℂ, Tr * ‖τ (a x)‖ ^ 2 ≤ κ τ ^ 2 * nrm S τ x) :
    Real.sqrt (∏ _τ : E →+* ℂ, Tr) /
      ((g_idx L (L ⊓ (k_O E).comap (a.restrictScalars (𝓞 E))) : ℝ) * ∏ τ : E →+* ℂ, κ τ) ≤ latDet S L := by sorry
