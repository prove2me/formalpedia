-- Prove2me | Theorems.hex_78.hex_6b.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_incl
-- name    : Formalism.MainNotions.LatticeGluingRadicals.j_incl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:15:34.706961+00:00
-- url     : https://prove2.me/theorems/786b4ab9-24f1-5ac9-92fa-397d9ce60ce9
-- title:
--   Lattice Gluing Radicals: j incl
-- statement:
--   The Lattice Gluing Radicals construction uses the j incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7310-L7342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7310-L7342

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}

theorem Formalism.MainNotions.LatticeGluingRadicals.j_incl {u w : Fin e → S.V} (hou : ∀ i j, i ≠ j → S.hT (u i) (u j) = 0)
    (ha : ∀ i, S.hT (u i) (u i) ≠ 0) {L₁ L₂ : Submodule (𝓞 E) S.V}
    (hs₁ : spanE S L₁ = Submodule.span E (Set.range u)) (B : Matrix (Fin e) (Fin e) E) (g : ℕ) (hg : 0 < g)
    (hint : ∀ x y : Fin e → E, j_iota u x ∈ L₁ → j_iota w y ∈ L₂ →
      ∃ o : 𝓞 E, ∑ i, star (x i) * ∑ j, B i j * y j = (g : E) * (o : E))
    (hd : (Matrix.diagonal (fun i => (S.hT (u i) (u i))⁻¹) * B).det ≠ 0) :
    ∀ y ∈ L₂.comap (j_iotaO w), ∃ d ∈ (dualIn S L₁).comap (j_iotaO u),
      j_matEquiv (Matrix.diagonal (fun i => (S.hT (u i) (u i))⁻¹) * B) hd y = (g : E) • d := by sorry
